import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Tier1
import TcpLayer.Lemmas.Handshake.Conn.Specs
import TcpLayer.Lemmas.Timers.BackoffIdle
/-! # Phase 4 `output.Conn.retransmit_timeout` specification (`TcpLayerTopTimersRetransmit`)

All four branches: `restore_time_wait`, `listen_again`, R2 `close_row`, and the
non-closing RTO backoff.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRto

/-! ## 4. `output.Conn.retransmit_timeout` -/

/-- Branch outcome classification for `output.Conn.retransmit_timeout`. -/
inductive RtoOutcome {B E : Type} (row : conn.Conn B E) (now : U64) where
  /-- R2 reached on a TIME-WAIT-reopened `SynReceived`: restored to `TimeWait`. -/
  | restoreTimeWait (row' : conn.Conn B E)
  /-- R2 reached on a passive `SynReceived`: returned to `Listen`. -/
  | listenAgain (row' : conn.Conn B E)
  /-- R2 reached on any other connection: closed with `CloseReport.Aborted`. -/
  | closeR2 (row' : conn.Conn B E)
  /-- Non-closing RTO backoff: SACK/Karn/ECN-hold cleared, CC/RTT backed off, timer re-armed. -/
  | backoff (row' : conn.Conn B E) (zwp : Bool) (c' : congestion.Congestion)
      (cb' : congestion.Cubic) (rtt' : fictionet_core.rtt.Tcp) (mask : U8)

/-- The Limited Transmit state reset at the start of a retransmission timeout. -/
abbrev clearLimitedTransmit {B E : Type} (row : conn.Conn B E) : conn.Conn B E :=
  let limited := (row.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8
  { row with
    incarnation.cold_mask := if limited then row.incarnation.cold_mask &&& ~~~ conn.COLD_LIMITED else row.incarnation.cold_mask
    incarnation.send_cold := { row.send_cold with
      limited_sent := if limited then 0#u64 else row.send_cold.limited_sent
      limited_credit := if limited then 0#u8 else row.send_cold.limited_credit } }

theorem clearLimitedTransmit_run {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    conn.Conn.clear_limited_transmit bR bM eR eM row = ok (clearLimitedTransmit row) := by
  unfold conn.Conn.clear_limited_transmit clearLimitedTransmit
  simp only [lift, bind_ok]
  split <;> rename_i h <;> simp [h]

theorem clearLimitedTransmit_deferred {B E : Type} (row : conn.Conn B E) :
    ((clearLimitedTransmit row).incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold clearLimitedTransmit
  dsimp only
  split
  · rw [UScalar.val_and, Nat.and_assoc]
    congr 1
    unfold conn.COLD_LIMITED conn.COLD_DEFERRED
    decide
  · rfl

/-- Clearing Limited Transmit keeps the `COLD_IW` bit. -/
theorem clearLimitedTransmit_iw {B E : Type} (row : conn.Conn B E) :
    ((clearLimitedTransmit row).incarnation.cold_mask.val &&& conn.COLD_IW.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
  unfold clearLimitedTransmit
  dsimp only
  split
  · rw [UScalar.val_and, Nat.and_assoc]
    congr 1
    unfold conn.COLD_LIMITED conn.COLD_IW
    decide
  · rfl

/-- A credit owed only with `COLD_LIMITED` set is cleared. -/
theorem clearLimitedTransmit_credit_zero {B E : Type} (row : conn.Conn B E)
    (h : row.send_cold.limited_credit ≠ 0#u8 → (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) :
    (clearLimitedTransmit row).send_cold.limited_credit = 0#u8 := by
  unfold clearLimitedTransmit
  dsimp only
  split
  · rfl
  · rename_i nb
    by_contra c
    apply h c
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at nb
    have := congrArg UScalar.val nb
    rw [UScalar.val_and] at this
    exact this

/-- The count immediately after this RTO, before either retry threshold is checked. -/
def rtoExpiryCount {B E : Type} (row : conn.Conn B E) : U8 :=
  let zwp := decide (row.send.una ≠ row.send.iss) && decide (row.send.window = 0#u64)
  let since := if zwp then row.retrans.probe_since else row.retrans.retry_since
  let answered := match row.incarnation.probe_answered with | .Yes => true | .No => false
  if (decide (since < seq.FAR) && decide (¬ (zwp && answered) = true)) = true then
    core.num.U8.saturating_add row.retrans.retransmissions 1#u8
  else row.retrans.retransmissions

theorem rtoExpiryCount_of_eligible {B E : Type} (row : conn.Conn B E)
    (finite : (if !decide (row.send.una = row.send.iss) && (row.send.window == 0#u64)
      then row.retrans.probe_since else row.retrans.retry_since).val < seq.FAR.val)
    (unanswered : ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧
      row.incarnation.probe_answered = .Yes)) :
    rtoExpiryCount row = core.num.U8.saturating_add row.retrans.retransmissions 1#u8 := by
  unfold rtoExpiryCount
  by_cases syn : row.send.una = row.send.iss <;>
    by_cases window : row.send.window = 0#u64 <;>
    cases probe : row.incarnation.probe_answered <;>
    simp_all [UScalar.lt_equiv]

private theorem bind_eq_of_ok {α β : Type _} {m : Result α} {f : α → Result β} {v : α}
    (hm : m = ok v) : (do let x ← m; f x) = f v := by
  rw [hm, bind_ok]

private theorem bind_exists_of_ok {α β : Type _} {m : Result α} {f : α → Result β}
    {P : β → Prop} (v : α) (hm : m = ok v) (h : ∃ r, f v = ok r ∧ P r) :
    ∃ r, (do let x ← m; f x) = ok r ∧ P r := by
  rw [hm, bind_ok]; exact h

private theorem bind_exists_of_ok_gen {α β : Type _} {m : Result α} {f : α → Result β}
    {P : β → Prop} (v : α) (hm : m = ok v) (h : ∀ x, x = v → ∃ r, f x = ok r ∧ P r) :
    ∃ r, (do let x ← m; f x) = ok r ∧ P r := by
  rw [hm, bind_ok]; exact h v rfl

private theorem retransmit_rto_tail {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self1 : conn.Conn B E) (una iss win now : U64)
    (huna : self1.send.una = una) (hiss : self1.send.iss = iss)
    (hcfg : self1.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                                 minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config self1.rtt_config).Valid)
    (hbounded : (RttProofs.tcp self1.rtt).Bounded)
    (hrto_lo : 1000 ≤ self1.rtt.rto.val) (hrto_hi : self1.rtt.rto.val ≤ 60000) :
    let syn : Bool := decide (una = iss)
    let next' : U64 := if syn then iss else una
    let resend' : conn.Resend :=
      if (win = 0#u64) ∧ !syn ∧
         0 < self1.send_buffer.len.val - (next'.val - una.val)
      then conn.Resend.First else conn.Resend.No
    ∃ (rtt' : fictionet_core.rtt.Tcp) (retrans' : U64),
      (do
        let t ← fictionet_core.rtt.Tcp.expire self1.rtt_config self1.rtt (una = iss)
        let i4 ← if una = iss then ok self1.send.iss else ok self1.send.una
        let i5 ← conn.Conn.unsent bR bM eR eM
          { self1 with incarnation.send := { self1.send with next := i4 }, incarnation.rtt := t }
        let r4 ←
          if ((¬ (una = iss)) && (win = 0#u64)) && (i5 > 0#u64)
          then ok conn.Resend.First
          else ok conn.Resend.No
        let i6 ← conn.Conn.rto_ms bR bM eR eM
          { self1 with incarnation.resend := r4, incarnation.timers := { self1.timers with persist := seq.FAR }, incarnation.send := { self1.send with next := i4 }, incarnation.rtt := t }
        let i7 ← lift (core.num.U64.saturating_add now i6)
        ok
          { self1 with
            incarnation.resend := r4,
            incarnation.timers := { self1.timers with retransmit := i7, persist := seq.FAR },
            incarnation.send := { self1.send with next := i4 },
            incarnation.rtt := t }) =
      ok
        { self1 with
          incarnation.resend := resend',
          incarnation.timers := { self1.timers with retransmit := retrans', persist := seq.FAR },
          incarnation.send := { self1.send with next := next' },
          incarnation.rtt := rtt' } ∧
      (RttProofs.tcp rtt').Bounded ∧
      rtt'.rto.val = min 60000 (2 * self1.rtt.rto.val) ∧
      1000 ≤ rtt'.rto.val ∧ rtt'.rto.val ≤ 60000 ∧
      rtt'.short_syn_timeout = (self1.rtt.short_syn_timeout || syn) ∧
      retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val ∧
      (RttProofs.tcp rtt').estimate = (RttProofs.tcp self1.rtt).estimate := by
  dsimp only
  set syn : Bool := decide (una = iss)
  set next' : U64 := if syn then iss else una
  set resend' : conn.Resend :=
    if (win = 0#u64) ∧ !syn ∧
       0 < self1.send_buffer.len.val - (next'.val - una.val)
    then conn.Resend.First else conn.Resend.No
  obtain ⟨rtt', hrtt_ex, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss⟩ :=
    rtt_expire_spec self1.rtt_config self1.rtt syn hcfg hvalid hbounded hrto_lo hrto_hi
  have estimate : (RttProofs.tcp rtt').estimate = (RttProofs.tcp self1.rtt).estimate := by
    obtain ⟨actual, selected, exactState⟩ := ok_of_spec
      (RttProofs.tcp_expire_spec self1.rtt_config self1.rtt syn hvalid hbounded)
    rw [hrtt_ex] at selected
    have same := ok_inj selected
    subst actual
    rw [exactState]
    rfl
  have hi3 : (if una = iss then ok self1.send.iss else ok self1.send.una) = ok next' := by
    rw [hiss, huna]
    by_cases h1 : una = iss
    · simp only [next', syn, h1, decide_true, ↓reduceIte]
    · simp only [next', syn, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  set rowUns : conn.Conn B E :=
    { self1 with incarnation.send := { self1.send with next := next' }, incarnation.rtt := rtt' }
  obtain ⟨u, hu, huv⟩ := conn_unsent_spec bR bM eR eM rowUns
  have huv' : u.val = self1.send_buffer.len.val - (next'.val - una.val) := by
    dsimp only [rowUns] at huv; rw [huna] at huv; exact huv
  have hr4 :
      (if ((decide (¬ (una = iss)) && decide (win = 0#u64)) && decide (u > 0#u64)) = true
       then ok conn.Resend.First
       else ok conn.Resend.No) = ok resend' := by
    by_cases hcond : (win = 0#u64) ∧ !syn ∧
        0 < self1.send_buffer.len.val - (next'.val - una.val)
    · have hcb : ((decide (¬ (una = iss)) && decide (win = 0#u64)) && decide (u > 0#u64)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff, huv']
        have hns : una ≠ iss := by
          intro h; have := hcond.2.1; simp only [syn, h, decide_true, Bool.not_true, Bool.false_eq_true] at this
        exact ⟨⟨hns, hcond.1⟩, hcond.2.2⟩
      rw [ite_eq_left hcb]; dsimp only [resend']; rw [ite_eq_left hcond]
    · have hcb : ¬ (((decide (¬ (una = iss)) && decide (win = 0#u64)) && decide (u > 0#u64)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, uscalar_gt_iff, huv']
        rintro ⟨⟨h3, h1⟩, h2'⟩
        exact hcond ⟨h1, by simp only [syn, h3, decide_false, Bool.not_false], h2'⟩
      rw [ite_eq_right hcb]; dsimp only [resend']; rw [ite_eq_right hcond]
  set rowRto : conn.Conn B E :=
    { self1 with
      incarnation.resend := resend',
      incarnation.timers := { self1.timers with persist := seq.FAR },
      incarnation.send := { self1.send with next := next' },
      incarnation.rtt := rtt' }
  obtain ⟨rto_u64, hrto_ms, hrto_ms_v⟩ := conn_rto_ms_spec bR bM eR eM rowRto
  set retrans' := core.num.U64.saturating_add now rto_u64
  have hretrans_v : retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val := by
    have hfar : rtt'.rto.val ≤ seq.FAR.val := by rw [seq_FAR_nat]; omega
    have hms_eq : rto_u64.val = rtt'.rto.val := by
      have : rowRto.incarnation.rtt = rtt' := rfl
      rw [this] at hrto_ms_v; omega
    rw [show retrans' = core.num.U64.saturating_add now rto_u64 from rfl, u64_sat_add_val, hms_eq]
  refine ⟨rtt', retrans', ?_, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss, hretrans_v, estimate⟩
  rw [hrtt_ex, bind_ok, hi3, bind_ok, hu, bind_ok, hr4, bind_ok, hrto_ms, bind_ok]
  simp only [lift, bind_ok]
  rfl

open Classical in
private theorem retransmit_timeout_r2 {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (h2 :
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let zwpAnswered : Prop :=
        row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAnswered) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let zwpAnswered : Prop :=
      row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
    let r1Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAnswered
    let rowR1 : conn.Conn B E :=
      if r1Hit then
        { clearLimitedTransmit row with
          incarnation.cold_mask := if row.retrans.r1_advised then (clearLimitedTransmit row).incarnation.cold_mask
            else (clearLimitedTransmit row).incarnation.cold_mask ||| conn.COLD_RX,
          incarnation.retrans := { row.retrans with
            retransmissions := rtoExpiryCount row
            r1_advised := true
            negative_advice_owed := true },
          reports :=
            match row.retrans.r1_advised, row.settings.reports with
            | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
            | _, _ => row.reports }
      else { clearLimitedTransmit row with incarnation.retrans := { row.retrans with retransmissions := rtoExpiryCount row } }
    ∃ row',
      output.Conn.retransmit_timeout bR bM eR eM row now = ok row' ∧
      (row.incarnation.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true →
        ∃ self1 b4,
          arrive.Conn.restore_time_wait bR bM eR eM rowR1 = ok self1 ∧
          conn.Conn.time_wait_due bR bM eR eM self1 now = ok b4 ∧
          (b4 = true →
            arrive.Conn.close_row bR bM eR eM
              { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } } = ok row') ∧
          (b4 = false → row' = self1)) ∧
      (row.incarnation.state = .SynReceived ∧ ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∧
        row.incarnation.opened = conn.Opened.Passive →
        arrive.Conn.listen_again bR bM eR eM rowR1 = ok row') ∧
      (¬ (row.incarnation.state = .SynReceived ∧
          ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
            row.incarnation.opened = conn.Opened.Passive)) →
        ∃ rs, conn.ReopenState.NONE = rs ∧
          row' = { rowR1 with
            incarnation.state := conn.State.Closed,
            owes := match rowR1.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
            incarnation.ack_owed := false,
            changed := true,
            incarnation.keep_alive_owed := conn.KeepAlive.No,
            incarnation.cold_mask := rowR1.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
            incarnation.timers := conn.Timers.NONE,
            incarnation.send := { rowR1.send with fin := conn.Fin.None },
            incarnation.retrans.first_handoff := .None,
            send_buffer := { rowR1.send_buffer with start := 0#usize, len := 0#usize },
            recv_buffer := { rowR1.recv_buffer with start := 0#usize, len := 0#usize },
            early := { rowR1.early with len := 0#usize, dropped := 0#u64 },
            sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 },
            reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
            incarnation.keep_alive_at := seq.FAR,
            incarnation.user_timeout_at := seq.FAR,
            incarnation.tw_at_far := false,
            reopen := rs }) := by
  dsimp only at h2 ⊢
  unfold output.Conn.retransmit_timeout
  rw [clearLimitedTransmit_run bR bM eR eM row, bind_ok]
  dsimp only [clearLimitedTransmit]
  set syn : Bool := decide (row.send.una = row.send.iss)
  set zwp : Bool := !syn && (row.send.window == 0#u64)
  set since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
  rw [bind_eq_of_ok (v := since) (by
    by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
      simp [since, zwp, syn, h1, h2'])]
  obtain ⟨el, hel, helv⟩ := seq_sub0_spec now since
  rw [hel, bind_ok]
  set r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
  rw [bind_eq_of_ok (v := (row.settings, r2)) (by
    by_cases h1 : row.send.una = row.send.iss <;> simp [r2, syn, h1])]
  simp only [uncurry_apply_pair]
  set pa : Bool := match row.incarnation.probe_answered with | .Yes => true | .No => false
  have hpa_iff : pa = true ↔ row.incarnation.probe_answered = conn.Answered.Yes := by
    dsimp only [pa]; cases row.incarnation.probe_answered <;> simp
  apply bind_exists_of_ok pa (by dsimp only [pa]; cases row.incarnation.probe_answered <;> rfl)
  apply bind_exists_of_ok (rtoExpiryCount row) (by
    unfold rtoExpiryCount
    by_cases hs : row.send.una = row.send.iss <;> by_cases hw : row.send.window = 0#u64 <;>
      cases probe : row.incarnation.probe_answered <;> simp [since, zwp, syn, hs, hw, pa, probe] <;> split <;> rfl)
  set zwpAns : Prop :=
    row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
  set r1Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAns
  set r2Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAns
  set rowR1 : conn.Conn B E :=
    if r1Hit then
      { clearLimitedTransmit row with
        incarnation.cold_mask := if row.retrans.r1_advised then (clearLimitedTransmit row).incarnation.cold_mask
          else (clearLimitedTransmit row).incarnation.cold_mask ||| conn.COLD_RX,
        incarnation.retrans := { row.retrans with
          retransmissions := rtoExpiryCount row
          r1_advised := true
          negative_advice_owed := true },
        reports :=
          match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
          | _, _ => row.reports }
    else { clearLimitedTransmit row with incarnation.retrans := { row.retrans with retransmissions := rtoExpiryCount row } }
  have hr1_cond_iff :
      (((decide (since < seq.FAR) && decide (rtoExpiryCount row >= conn.R1_RETRANSMISSIONS)) &&
        decide (¬ ((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
          pa) = true)) = true) ↔ r1Hit := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      helv, hpa_iff, r1Hit, zwpAns]
    tauto
  apply bind_exists_of_ok (rowR1.incarnation.cold_mask, rowR1.retrans.r1_advised, rowR1.retrans.negative_advice_owed, row.settings, rowR1.reports)
    (by
      by_cases h1 : r1Hit
      · have ht := hr1_cond_iff.mpr h1
        rw [ite_eq_left ht]
        simp only [rowR1, h1, ↓reduceIte]
        cases ha : row.retrans.r1_advised with
        | true => simp only [↓reduceIte, bind_ok, uncurry_apply_pair]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
          cases he : row.settings.reports with
          | Off => simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          | On => simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      · have hf : ¬ (((decide (since < seq.FAR) && decide (rtoExpiryCount row >= conn.R1_RETRANSMISSIONS)) &&
            decide (¬ ((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
              pa) = true)) = true) := fun ht => h1 (hr1_cond_iff.mp ht)
        rw [ite_eq_right hf]
        simp only [rowR1, h1, ↓reduceIte])
  simp only [uncurry_apply_pair]
  have hr2_cond_iff :
      (((((decide (since < seq.FAR) && decide (rtoExpiryCount row > conn.R1_RETRANSMISSIONS)) && decide (r2 < seq.FAR)) && decide (el >= r2)) &&
        decide (¬ ((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
          pa) = true)) = true) ↔ r2Hit := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      helv, hpa_iff, r2Hit, zwpAns]
    tauto
  have hrowR1_eq : { clearLimitedTransmit row with
      incarnation.state := row.incarnation.state,
      incarnation.cold_mask := rowR1.incarnation.cold_mask,
      incarnation.retrans := { row.retrans with
        retransmissions := rtoExpiryCount row,
        r1_advised := rowR1.retrans.r1_advised,
        negative_advice_owed := rowR1.retrans.negative_advice_owed },
      reports := rowR1.reports } = rowR1 := by
    dsimp only [rowR1]
    by_cases h1 : r1Hit
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
  have hrowR1_eq2 : { clearLimitedTransmit row with
      incarnation.state := row.incarnation.state,
      incarnation.cold_mask := rowR1.incarnation.cold_mask,
      incarnation.opened := row.incarnation.opened,
      incarnation.retrans := { row.retrans with
        retransmissions := rtoExpiryCount row,
        r1_advised := rowR1.retrans.r1_advised,
        negative_advice_owed := rowR1.retrans.negative_advice_owed },
      reports := rowR1.reports } = rowR1 := by
    dsimp only [rowR1]
    by_cases h1 : r1Hit
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
  have ht2 := hr2_cond_iff.mpr h2
  rw [ite_eq_left ht2]
  set isSynRx : Bool := match row.incarnation.state with | .SynReceived => true | _ => false
  have hisSynRx_iff : isSynRx = true ↔ row.incarnation.state = conn.State.SynReceived := by
    dsimp only [isSynRx]; cases row.incarnation.state <;> simp
  apply bind_exists_of_ok (row.incarnation.state, isSynRx) (by dsimp only [isSynRx]; cases row.incarnation.state <;> rfl)
  simp only [uncurry_apply_pair, TcpLayerTier1.reopen_has_saved_eq, bind_ok]
  by_cases hrtw : row.incarnation.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true
  · have hrtw_b : ((isSynRx && row.reopen.from_tw) &&
        row.reopen.saved.isSome) = true := by simp [hisSynRx_iff.mpr hrtw.1, hrtw.2.1, hrtw.2.2]
    simp only [hrtw_b, ↓reduceIte, hrowR1_eq, arrive.Conn.restore_time_wait_at]
    obtain ⟨saved, existsSaved⟩ := Option.isSome_iff_exists.mp hrtw.2.2
    have present : rowR1.reopen.saved = some saved := by
      dsimp only [rowR1]
      split <;> exact existsSaved
    obtain ⟨mask, hres, _⟩ := restore_time_wait_spec bR bM eR eM rowR1 saved present
    let self1 := { timeWaitRestoreRow rowR1 saved with incarnation.cold_mask := mask, changed := true }
    obtain ⟨b4, hb4, _⟩ := time_wait_due_spec bR bM eR eM self1 now
    cases b4 with
    | true =>
      obtain ⟨_, row', _, hcl, _, _, _, _, _⟩ := close_row_spec bR bM eR eM
        { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
      refine ⟨row', by rw [hres, bind_ok, hb4, bind_ok]; simp only [↓reduceIte]; exact hcl,
        fun _ => ⟨self1, true, hres, hb4, fun _ => hcl, (fun h => by cases h)⟩,
        fun h => absurd ⟨hrtw.2.1, hrtw.2.2⟩ h.2.1,
        fun h => absurd ⟨hrtw.1, Or.inl ⟨hrtw.2.1, hrtw.2.2⟩⟩ h⟩
    | false =>
      refine ⟨self1, by rw [hres, bind_ok, hb4, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl,
        fun _ => ⟨self1, false, hres, hb4, (fun h => by cases h), fun _ => rfl⟩,
        fun h => absurd ⟨hrtw.2.1, hrtw.2.2⟩ h.2.1,
        fun h => absurd ⟨hrtw.1, Or.inl ⟨hrtw.2.1, hrtw.2.2⟩⟩ h⟩
  · have hrtw_b : ¬ (((isSynRx && row.reopen.from_tw) &&
        row.reopen.saved.isSome) = true) := by
      simp only [Bool.and_eq_true, hisSynRx_iff]
      rintro ⟨⟨h1, h2'⟩, h3⟩; exact hrtw ⟨h1, h2', h3⟩
    simp only [hrtw_b, ↓reduceIte]
    set isPass : Bool := match row.incarnation.opened with | .Passive => true | .Active => false
    have hisPass_iff : isPass = true ↔ row.incarnation.opened = conn.Opened.Passive := by
      dsimp only [isPass]; cases row.incarnation.opened <;> simp
    apply bind_exists_of_ok isSynRx (by dsimp only [isSynRx]; cases row.incarnation.state <;> rfl)
    apply bind_exists_of_ok (row.incarnation.opened, isPass) (by dsimp only [isPass]; cases row.incarnation.opened <;> rfl)
    simp only [uncurry_apply_pair]
    by_cases hpas : row.incarnation.state = .SynReceived ∧ row.incarnation.opened = conn.Opened.Passive
    · have hpas_b : (isSynRx && isPass) = true := by
        simp [hisSynRx_iff.mpr hpas.1, hisPass_iff.mpr hpas.2]
      simp only [hpas_b, ↓reduceIte, hrowR1_eq2]
      obtain ⟨_, row', _, hres, _, _, _, _, _⟩ := listen_again_spec bR bM eR eM rowR1
      exact ⟨row', hres, fun h => absurd h hrtw, fun _ => hres,
        fun h => absurd ⟨hpas.1, Or.inr hpas.2⟩ h⟩
    · have hpas_b : ¬ ((isSynRx && isPass) = true) := by
        simp only [Bool.and_eq_true, hisSynRx_iff, hisPass_iff]; exact hpas
      simp only [hpas_b, ↓reduceIte, ring.Ring.clear, assemble.Runs.clear, bind_ok]
      set rowMid : conn.Conn B E :=
        { rowR1 with
          send_buffer := { rowR1.send_buffer with start := 0#usize, len := 0#usize },
          recv_buffer := { rowR1.recv_buffer with start := 0#usize, len := 0#usize },
            early := { rowR1.early with len := 0#usize, dropped := 0#u64 },
          reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
          sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 } }
      have hmid_eq : { clearLimitedTransmit row with
          incarnation.state := row.incarnation.state,
          incarnation.cold_mask := rowR1.incarnation.cold_mask,
          send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize },
          recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize },
            early := { row.early with len := 0#usize, dropped := 0#u64 },
          incarnation.opened := row.incarnation.opened,
          incarnation.retrans := { row.retrans with
            retransmissions := rtoExpiryCount row,
            r1_advised := rowR1.retrans.r1_advised,
            negative_advice_owed := rowR1.retrans.negative_advice_owed },
          reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
          sacked := { row.sacked with len := 0#usize, dropped := 0#u64 } } = rowMid := by
        dsimp only [rowMid, rowR1]
        by_cases h1 : r1Hit
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1]
      rw [hmid_eq]
      obtain ⟨rs, row', hrs_eq, hcl_eq, hrow'_eq, _, _, _, _⟩ := close_row_spec bR bM eR eM rowMid
      exact ⟨row', hcl_eq, fun h => absurd h hrtw, fun h => absurd ⟨h.1, h.2.2⟩ hpas,
        fun _ => ⟨rs, hrs_eq, hrow'_eq⟩⟩

/-- The deferred first segment still has no flight to rebuild after its RTO. -/
def WaitingBackoff {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (marked after : conn.Conn B E) (now : U64) : Prop :=
  ∃ (rtt : fictionet_core.rtt.Tcp) (deadline : U64),
    (RttProofs.tcp rtt).Bounded ∧
    rtt.rto.val = min 60000 (2 * marked.rtt.rto.val) ∧
    1000 ≤ rtt.rto.val ∧ rtt.rto.val ≤ 60000 ∧
    rtt.short_syn_timeout =
      (marked.rtt.short_syn_timeout || decide (marked.send.una = marked.send.iss)) ∧
    deadline.val = min (now.val + rtt.rto.val) seq.FAR.val ∧
    let backed := { marked with
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)),
      incarnation.timers.retransmit := deadline, incarnation.rtt := rtt,
      incarnation.congestion.recover := marked.incarnation.send.una,
      incarnation.keep_alive_owed := conn.KeepAlive.No }
    (marked.incarnation.idle = .Off ∧ after = backed) ∨
    (marked.incarnation.idle = .On ∧ ∃ (ko : conn.KeepAlive) (ka ut idle wake : U64),
      (ko = conn.KeepAlive.Owed ↔
        (keepAliveDeadline backed ≤ now.val ∧ keepAliveDeadline backed < seq.FAR.val)) ∧
      alive.Conn.arm_idle bR bM eR eM { backed with incarnation.keep_alive_owed := ko } = ok after ∧
      after = { backed with
        incarnation.keep_alive_owed := ko
        incarnation.keep_alive_at := ka
        incarnation.user_timeout_at := ut
        incarnation.timers.idle := idle
        incarnation.timers.wake := wake })

private theorem retransmit_rto_waiting {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (marked : conn.Conn B E) (now : U64)
    (cfg : marked.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config marked.rtt_config).Valid)
    (bounded : (RttProofs.tcp marked.rtt).Bounded)
    (floor : 1000 ≤ marked.rtt.rto.val) (cap : marked.rtt.rto.val ≤ 60000) :
    ∃ after,
      output.Conn.backoff_waiting_first bR bM eR eM marked now
        (decide (marked.send.una = marked.send.iss)) = ok after ∧
      WaitingBackoff bR bM eR eM marked after now ∧ (RttProofs.tcp after.rtt).estimate =
        (RttProofs.tcp marked.rtt).estimate := by
  let syn : Bool := decide (marked.send.una = marked.send.iss)
  obtain ⟨rtt, expiry, rttBounded, rttValue, rttFloor, rttCap, rttShort⟩ :=
    rtt_expire_spec marked.rtt_config marked.rtt syn cfg valid bounded floor cap
  obtain ⟨rto, rtoRead, rtoValue⟩ := conn_rto_ms_spec bR bM eR eM
    { marked with
      incarnation.rtt := rtt
      incarnation.congestion.recover := marked.incarnation.send.una
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)) }
  change rto.val = min rtt.rto.val seq.FAR.val at rtoValue
  have far : 60000 ≤ seq.FAR.val := by rw [seq_FAR_nat]; decide
  rw [Nat.min_eq_left (le_trans rttCap far)] at rtoValue
  let deadline := core.num.U64.saturating_add now rto
  have deadlineValue : deadline.val = min (now.val + rtt.rto.val) seq.FAR.val := by
    dsimp only [deadline]; rw [u64_sat_add_val, rtoValue]
  obtain ⟨actual, selected, exactState⟩ :=
    ok_of_spec (RttProofs.tcp_expire_spec marked.rtt_config marked.rtt syn valid bounded)
  rw [expiry] at selected
  have same := ok_inj selected
  subst actual
  let backed : conn.Conn B E :=
    { marked with
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)),
      incarnation.timers.retransmit := deadline, incarnation.rtt := rtt,
      incarnation.congestion.recover := marked.incarnation.send.una,
      incarnation.keep_alive_owed := conn.KeepAlive.No }
  have sameEstimate : (RttProofs.tcp rtt).estimate = (RttProofs.tcp marked.rtt).estimate := by
    rw [exactState]
    rfl
  have runTail : output.Conn.backoff_waiting_first bR bM eR eM marked now syn =
      (do
        let active ← alive.Conn.idle_on bR bM eR eM backed
        if active then do
          let s1 ← alive.Conn.arm_idle bR bM eR eM backed
          let b1 ← seq.reached s1.incarnation.keep_alive_at now
          if b1 then do
            let s2 ← alive.Conn.keep_alive_due bR bM eR eM s1 now
            alive.Conn.arm_idle bR bM eR eM s2
          else ok s1
        else ok backed) := by
    unfold output.Conn.backoff_waiting_first
    rw [TcpLayerTier1.waiting_first_ecn_read, bind_ok, expiry, bind_ok, rtoRead, bind_ok]
    simp only [lift, bind_ok]
    rfl
  by_cases off : marked.incarnation.idle = .Off
  · have inactive : alive.Conn.idle_on bR bM eR eM backed = ok false := by
      unfold alive.Conn.idle_on
      change (match marked.incarnation.idle with | .Off => ok false | .On => ok true) = _
      rw [off]
    refine ⟨backed, runTail.trans ?_, ⟨rtt, deadline, rttBounded, rttValue, rttFloor, rttCap,
      rttShort, deadlineValue, Or.inl ⟨off, rfl⟩⟩, sameEstimate⟩
    rw [inactive, bind_ok]
    rfl
  · have enabled : marked.incarnation.idle = .On := by
      cases read : marked.incarnation.idle
      · exact (off read).elim
      · rfl
    obtain ⟨after, tail⟩ := TcpLayerTopTimersBackoffIdle.backoff_idle_tail_ok bR bM eR eM backed now
    obtain ⟨ko, hko, arm⟩ :=
      TcpLayerTopTimersBackoffIdle.backoff_idle_tail bR bM eR eM backed after now rfl tail
    obtain ⟨ka, ut, idle, wake, arm', _, _, _, _, _⟩ :=
      TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM
        { backed with incarnation.keep_alive_owed := ko }
    have shape := ok_inj (arm.symm.trans arm')
    have active : alive.Conn.idle_on bR bM eR eM backed = ok true := by
      unfold alive.Conn.idle_on
      change (match marked.incarnation.idle with | .Off => ok false | .On => ok true) = _
      rw [enabled]
    refine ⟨after, runTail.trans ?_, ⟨rtt, deadline, rttBounded, rttValue, rttFloor, rttCap,
      rttShort, deadlineValue, Or.inr ⟨enabled, ko, ka, ut, idle, wake, hko, arm, shape⟩⟩,
      by rw [shape]; exact sameEstimate⟩
    rw [active, bind_ok]
    exact tail

open Classical in
private theorem retransmit_timeout_backoff {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (_huna : row.send.una.val ≤ row.send.max.val)
    (_hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hcfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbounded : (RttProofs.tcp row.rtt).Bounded)
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000)
    (h2 : ¬ (
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let zwpAnswered : Prop :=
        row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAnswered)) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let beyond : Bool := TcpLayerTier1.flightBeyondProbe row.incarnation
    let zwpAnswered : Prop :=
      row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
    let r1Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAnswered
    let rowR1 : conn.Conn B E :=
      if r1Hit then
        { clearLimitedTransmit row with
          incarnation.cold_mask := if row.retrans.r1_advised then (clearLimitedTransmit row).incarnation.cold_mask
            else (clearLimitedTransmit row).incarnation.cold_mask ||| conn.COLD_RX,
          incarnation.retrans := { row.retrans with
            retransmissions := rtoExpiryCount row
            r1_advised := true
            negative_advice_owed := true },
          reports :=
            match row.retrans.r1_advised, row.settings.reports with
            | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
            | _, _ => row.reports }
      else { clearLimitedTransmit row with incarnation.retrans := { row.retrans with retransmissions := rtoExpiryCount row } }
    ∃ row',
      output.Conn.retransmit_timeout bR bM eR eM row now = ok row' ∧
      ((row.send.max = row.send.una ∧ WaitingBackoff bR bM eR eM rowR1 row' now) ∨
       (row.send.max ≠ row.send.una ∧
        ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic) (rtt' : fictionet_core.rtt.Tcp) (mask : U8)
        (cwr_owed' : Bool) (red_until' pls' ple' next' : U64) (resend' : conn.Resend) (retrans' : U64),
        (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (mask.val &&& conn.COLD_IW.val) = (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) ∧
        (RttProofs.tcp rtt').Bounded ∧
        rtt'.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
        1000 ≤ rtt'.rto.val ∧ rtt'.rto.val ≤ 60000 ∧
        rtt'.short_syn_timeout = (row.rtt.short_syn_timeout || syn) ∧
        next' = (if syn then row.send.iss else row.send.una) ∧
        retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val ∧
        ((row.congestion.recovery = .Fast →
            pls'.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
            ple'.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
          (row.congestion.recovery ≠ .Fast →
            pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end)) ∧
        (zwp = true →
          (beyond = false →
            c' = { row.congestion with
              duplicate_acks := 0#u64
              recovery := .None
              recover := c'.recover } ∧ c'.recover.val = row.send.max.val - 1 ∧
            cb' = row.cc.cubic ∧
            cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
          (beyond = true →
            (row.incarnation.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
            (row.incarnation.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
            (row.settings.algorithm = .Reno →
              ∃ fl cT, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.timeout row.congestion fl row.send.max
                  (row.send.una < row.send_cold.timer_resent_end) = ok cT ∧
                c' = { cT with recovery := .None } ∧ cb' = row.cc.cubic) ∧
            (row.settings.algorithm = .Cubic →
              ∃ fl cT, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max
                  (row.send.una < row.send_cold.timer_resent_end) = ok (cT, cb') ∧
                c' = { cT with recovery := .None }))) ∧
        (zwp = false →
          (row.incarnation.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
          (row.incarnation.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
          (row.settings.algorithm = .Reno →
            ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
              fl.val = row.send.max.val - row.send.una.val ∧
              congestion.timeout row.congestion fl row.send.max
                (row.send.una < row.send_cold.timer_resent_end) = ok c' ∧
              cb' = row.cc.cubic) ∧
          (row.settings.algorithm = .Cubic →
            ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
              fl.val = row.send.max.val - row.send.una.val ∧
              congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max
                (row.send.una < row.send_cold.timer_resent_end) = ok (c', cb'))) ∧
        (resend' = if (row.send.window = 0#u64) ∧ !syn ∧
            0 < row.send_buffer.len.val - (next'.val - row.send.una.val)
          then conn.Resend.First else conn.Resend.No) ∧
        row' = { rowR1 with
          incarnation.cold_mask := mask,
          incarnation.resend := resend',
          incarnation.timers := { rowR1.timers with persist := seq.FAR, retransmit := retrans' },
          incarnation.send := { rowR1.send with next := next' },
          incarnation.congestion := c',
          incarnation.rtt := rtt',
          incarnation.karn := { rowR1.karn with active := false },
          incarnation.ecn := { rowR1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
          incarnation.send_cold := { rowR1.send_cold with
            prev_loss_start := pls', prev_loss_end := ple',
            sack_resent := 0#u64, ep_seg_budget := 0#u64,
            ep_seg_sent := 0#u64 },
          sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 },
          incarnation.cc := { rowR1.cc with cubic := cb' } } ∧ ColdMaskSound row')) ∧
      (RttProofs.tcp row'.rtt).estimate = (RttProofs.tcp row.rtt).estimate := by
  dsimp only at h2 ⊢
  unfold output.Conn.retransmit_timeout
  rw [clearLimitedTransmit_run bR bM eR eM row, bind_ok]
  dsimp only [clearLimitedTransmit]
  set syn : Bool := decide (row.send.una = row.send.iss)
  set zwp : Bool := !syn && (row.send.window == 0#u64)
  set since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
  rw [bind_eq_of_ok (v := since) (by
    by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
      simp [since, zwp, syn, h1, h2'])]
  obtain ⟨el, hel, helv⟩ := seq_sub0_spec now since
  rw [hel, bind_ok]
  set r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
  rw [bind_eq_of_ok (v := (row.settings, r2)) (by
    by_cases h1 : row.send.una = row.send.iss <;> simp [r2, syn, h1])]
  simp only [uncurry_apply_pair]
  set pa : Bool := match row.incarnation.probe_answered with | .Yes => true | .No => false
  have hpa_iff : pa = true ↔ row.incarnation.probe_answered = conn.Answered.Yes := by
    dsimp only [pa]; cases row.incarnation.probe_answered <;> simp
  apply bind_exists_of_ok pa (by dsimp only [pa]; cases row.incarnation.probe_answered <;> rfl)
  apply bind_exists_of_ok (rtoExpiryCount row) (by
    unfold rtoExpiryCount
    by_cases hs : row.send.una = row.send.iss <;> by_cases hw : row.send.window = 0#u64 <;>
      cases probe : row.incarnation.probe_answered <;> simp [since, zwp, syn, hs, hw, pa, probe] <;> split <;> rfl)
  set zwpAns : Prop :=
    row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
  set r1Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAns
  set r2Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAns
  set rowR1 : conn.Conn B E :=
    if r1Hit then
      { clearLimitedTransmit row with
        incarnation.cold_mask := if row.retrans.r1_advised then (clearLimitedTransmit row).incarnation.cold_mask
          else (clearLimitedTransmit row).incarnation.cold_mask ||| conn.COLD_RX,
        incarnation.retrans := { row.retrans with
          retransmissions := rtoExpiryCount row
          r1_advised := true
          negative_advice_owed := true },
        reports :=
          match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
          | _, _ => row.reports }
    else { clearLimitedTransmit row with incarnation.retrans := { row.retrans with retransmissions := rtoExpiryCount row } }
  have hr1_cond_iff :
      (((decide (since < seq.FAR) && decide (rtoExpiryCount row >= conn.R1_RETRANSMISSIONS)) &&
        decide (¬ ((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
          pa) = true)) = true) ↔ r1Hit := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      helv, hpa_iff, r1Hit, zwpAns]
    tauto
  apply bind_exists_of_ok (rowR1.incarnation.cold_mask, rowR1.retrans.r1_advised, rowR1.retrans.negative_advice_owed, row.settings, rowR1.reports)
    (by
      by_cases h1 : r1Hit
      · have ht := hr1_cond_iff.mpr h1
        rw [ite_eq_left ht]
        simp only [rowR1, h1, ↓reduceIte]
        cases ha : row.retrans.r1_advised with
        | true => simp only [↓reduceIte, bind_ok, uncurry_apply_pair]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
          cases he : row.settings.reports with
          | Off => simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          | On => simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      · have hf : ¬ (((decide (since < seq.FAR) && decide (rtoExpiryCount row >= conn.R1_RETRANSMISSIONS)) &&
            decide (¬ ((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
              pa) = true)) = true) := fun ht => h1 (hr1_cond_iff.mp ht)
        rw [ite_eq_right hf]
        simp only [rowR1, h1, ↓reduceIte])
  simp only [uncurry_apply_pair]
  have hr2_cond_iff :
      (((((decide (since < seq.FAR) && decide (rtoExpiryCount row > conn.R1_RETRANSMISSIONS)) && decide (r2 < seq.FAR)) && decide (el >= r2)) &&
        decide (¬ ((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
          pa) = true)) = true) ↔ r2Hit := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, uscalar_ge_iff,
      helv, hpa_iff, r2Hit, zwpAns]
    tauto
  have hf2 : ¬ ((((((decide (since < seq.FAR) && decide (rtoExpiryCount row > conn.R1_RETRANSMISSIONS)) && decide (r2 < seq.FAR)) && decide (el >= r2)) &&
      decide (¬ ((decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) &&
        pa) = true)) = true)) := fun ht => h2 (hr2_cond_iff.mp ht)
  rw [ite_eq_right hf2]
  by_cases waiting : row.send.max = row.send.una
  · simp only [waiting, ite_true]
    have config : rowR1.rtt_config = row.rtt_config := by
      dsimp only [rowR1]
      split <;> rfl
    have rtt : rowR1.rtt = row.rtt := by
      dsimp only [rowR1]
      split <;> rfl
    obtain ⟨after, run, backoff, estimate⟩ := retransmit_rto_waiting bR bM eR eM rowR1 now
      (config.trans hcfg) (by rwa [config]) (by rwa [rtt]) (by rwa [rtt]) (by rwa [rtt])
    refine ⟨after, ?_, Or.inl ⟨trivial, backoff⟩, ?_⟩
    · by_cases hit : r1Hit <;> simpa only [rowR1, hit, ite_true, ite_false] using run
    · rwa [rtt] at estimate
  simp only [waiting, ite_false, assemble.Runs.clear, bind_ok]
  -- Record prior Fast loss, then update congestion and ECN for the window.
  have hzwp_eq : (decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) = zwp := by
    by_cases h1 : row.send.una = row.send.iss <;> by_cases h2' : row.send.window = 0#u64 <;>
      simp [zwp, syn, h1, h2']
  obtain ⟨fl, hfl, hflv⟩ := congestion_flight_spec row.send.una row.send.max
  obtain ⟨span, hspan, hspanv⟩ := seq_max64_spec row.send_cold.loss_flight 1#u64
  obtain ⟨recover, hrecover, hrecoverv⟩ := seq_sub0_spec row.send.max 1#u64
  let resent : Bool := row.send.una < row.send_cold.timer_resent_end
  obtain ⟨cReno, hcReno, _, _, _, _, _, _⟩ :=
    congestion_timeout_spec row.congestion fl row.send.max resent hmss
  obtain ⟨cCubic, cbCubic, hcCubic, _, _, _, _, _, _⟩ :=
    congestion_cubic_timeout_spec row.congestion row.cc.cubic fl row.send.max resent hmss
  set ecnOn : Bool := match row.incarnation.agreed.ecn with | .On => true | .Off => false
  set recFast : Bool := match row.congestion.recovery with | .Fast => true | _ => false
  set beyond : Bool := TcpLayerTier1.flightBeyondProbe row.incarnation with hbeyond
  set cAlg : congestion.Congestion :=
    match row.settings.algorithm with | .Reno => cReno | .Cubic => cCubic
  set c' : congestion.Congestion :=
    if zwp && !beyond then
      { row.congestion with duplicate_acks := 0#u64, recovery := .None, recover := recover }
    else if zwp then { cAlg with recovery := .None } else cAlg
  set cb' : congestion.Cubic :=
    if zwp && !beyond then row.cc.cubic
    else match row.settings.algorithm with | .Reno => row.cc.cubic | .Cubic => cbCubic
  set cwr_owed' : Bool :=
    if zwp && !beyond then row.ecn.cwr_owed else (if ecnOn then true else row.ecn.cwr_owed)
  let red_until' : U64 := row.send.max
  set pls' : U64 :=
    if recFast then core.num.U64.saturating_add row.congestion.recover 1#u64
    else row.send_cold.prev_loss_start
  set ple' : U64 :=
    if recFast then core.num.U64.saturating_add row.send.max span
    else row.send_cold.prev_loss_end
  have hprev_loss :
      (row.congestion.recovery = .Fast →
        pls'.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
        ple'.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
      (row.congestion.recovery ≠ .Fast →
        pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end) := by
    constructor
    · intro hr
      simp [pls', ple', recFast, hr, u64_sat_add_val, hspanv]
    · intro hr
      have hrf : recFast = false := by
        dsimp only [recFast]
        cases hrec : row.congestion.recovery with
        | Fast => exact absurd hrec hr
        | None | Timeout => rfl
      simp [pls', ple', hrf]
  have hcc_zwp : (zwp = true →
        (beyond = false →
          c' = { row.congestion with
            duplicate_acks := 0#u64
            recovery := .None
            recover := c'.recover } ∧ c'.recover.val = row.send.max.val - 1 ∧
          cb' = row.cc.cubic ∧
          cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
        (beyond = true →
          (row.incarnation.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
          (row.incarnation.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
          (row.settings.algorithm = .Reno →
            ∃ fl cT, congestion.flight row.send.una row.send.max = ok fl ∧
              fl.val = row.send.max.val - row.send.una.val ∧
              congestion.timeout row.congestion fl row.send.max
                (row.send.una < row.send_cold.timer_resent_end) = ok cT ∧
              c' = { cT with recovery := .None } ∧ cb' = row.cc.cubic) ∧
          (row.settings.algorithm = .Cubic →
            ∃ fl cT, congestion.flight row.send.una row.send.max = ok fl ∧
              fl.val = row.send.max.val - row.send.una.val ∧
              congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max
                (row.send.una < row.send_cold.timer_resent_end) = ok (cT, cb') ∧
              c' = { cT with recovery := .None }))) := by
    intro hz
    refine ⟨fun hb => by simp [c', cb', cwr_owed', red_until', hz, hb, hrecoverv], fun hb => ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he; simp [cwr_owed', red_until', ecnOn, hz, hb, he]
    · intro he; simp [cwr_owed', red_until', ecnOn, hz, hb, he]
    · intro ha
      exact ⟨fl, cReno, hfl, hflv, by simpa [resent] using hcReno,
        by simp [c', cAlg, hz, hb, ha], by simp [cb', hz, hb, ha]⟩
    · intro ha
      refine ⟨fl, cCubic, hfl, hflv, ?_, by simp [c', cAlg, hz, hb, ha]⟩
      have hcb : cb' = cbCubic := by simp [cb', hz, hb, ha]
      rw [hcb]; simpa [resent] using hcCubic
  have hcc_nzwp : zwp = false →
      (row.incarnation.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
      (row.incarnation.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
      (row.settings.algorithm = .Reno →
        ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
          fl.val = row.send.max.val - row.send.una.val ∧
          congestion.timeout row.congestion fl row.send.max
            (row.send.una < row.send_cold.timer_resent_end) = ok c' ∧
          cb' = row.cc.cubic) ∧
      (row.settings.algorithm = .Cubic →
        ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
          fl.val = row.send.max.val - row.send.una.val ∧
          congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max
            (row.send.una < row.send_cold.timer_resent_end) = ok (c', cb')) := by
    intro hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro he; simp [cwr_owed', red_until', ecnOn, hz, he]
    · intro he; simp [cwr_owed', red_until', ecnOn, hz, he]
    · intro ha
      exact ⟨fl, hfl, hflv, by simpa [c', cAlg, hz, ha, resent] using hcReno, by simp [cb', hz, ha]⟩
    · intro ha
      exact ⟨fl, hfl, hflv, by simpa [c', cAlg, cb', hz, ha, resent] using hcCubic⟩
  apply bind_exists_of_ok (row.congestion.recovery, recFast)
    (by dsimp only [recFast]; cases row.congestion.recovery <;> rfl)
  simp only [uncurry_apply_pair]
  have hpl_ok : (if recFast = true then do
        let start ← lift (core.num.U64.saturating_add row.congestion.recover 1#u64)
        let width ← seq.max64 row.send_cold.loss_flight 1#u64
        let stop ← lift (core.num.U64.saturating_add row.send.max width)
        ok (start, stop)
      else ok (row.send_cold.prev_loss_start, row.send_cold.prev_loss_end)) =
      ok (pls', ple') := by
    cases hr : recFast <;> simp [pls', ple', hr, lift, hspan]
  apply bind_exists_of_ok (pls', ple') hpl_ok
  simp only [uncurry_apply_pair]
  apply bind_exists_of_ok beyond (TcpLayerTier1.flight_beyond_probe_ok _)
  apply bind_exists_of_ok (row.incarnation.agreed, c', cwr_owed',
      ({ cubic := cb' } : conn.Cc), row.settings)
    (by
      rw [hzwp_eq]
      cases hz : zwp with
      | true =>
        cases hb : beyond with
        | false =>
          simp only [↓reduceIte, c', cb', cwr_owed', hz, hb, hrecover, bind_ok, Bool.false_eq_true,
            not_false_eq_true, decide_true, Bool.and_self, Bool.not_false]
        | true =>
        simp only [Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          not_true_eq_false, decide_false]
        refine Eq.trans (bind_eq_of_ok (v := (row.incarnation.agreed.ecn, ecnOn)) (by dsimp only [ecnOn]; cases row.incarnation.agreed.ecn <;> rfl)) ?_
        simp only [uncurry_apply_pair]
        have hcwr_ok : (if ecnOn = true then ok true else ok row.ecn.cwr_owed) =
            ok cwr_owed' := by
          cases he : ecnOn <;> simp [cwr_owed', hz, hb, he]
        rw [hcwr_ok, bind_ok, hfl, bind_ok]
        have hcong_eq : { row.congestion with recovery := row.congestion.recovery } = row.congestion := rfl
        have hag_eq : { row.incarnation.agreed with ecn := row.incarnation.agreed.ecn } = row.incarnation.agreed := rfl
        dsimp only [resent] at hcReno hcCubic
        have hzw : (decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) = true :=
          hzwp_eq.trans hz
        cases halg : row.settings.algorithm with
        | Reno =>
          simp only [c', cb', cAlg, hz, hb, halg, Bool.true_and, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, hcong_eq, hcReno, bind_ok, uncurry_apply_pair, hag_eq, hzw]
        | Cubic =>
          simp only [c', cb', cAlg, hz, hb, halg, Bool.true_and, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, hcong_eq, hcCubic, bind_ok, uncurry_apply_pair, hag_eq, hzw]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        refine Eq.trans (bind_eq_of_ok (v := (row.incarnation.agreed.ecn, ecnOn)) (by dsimp only [ecnOn]; cases row.incarnation.agreed.ecn <;> rfl)) ?_
        simp only [uncurry_apply_pair]
        have hcwr_ok : (if ecnOn = true then ok true else ok row.ecn.cwr_owed) =
            ok cwr_owed' := by
          cases he : ecnOn <;> simp [cwr_owed', hz, he]
        rw [hcwr_ok, bind_ok, hfl, bind_ok]
        have hcong_eq : { row.congestion with recovery := row.congestion.recovery } = row.congestion := rfl
        have hag_eq : { row.incarnation.agreed with ecn := row.incarnation.agreed.ecn } = row.incarnation.agreed := rfl
        dsimp only [resent] at hcReno hcCubic
        have hzw : (decide (¬ (row.send.una = row.send.iss)) && decide (row.send.window = 0#u64)) = false :=
          hzwp_eq.trans hz
        cases halg : row.settings.algorithm with
        | Reno =>
          simp only [c', cb', cAlg, hz, halg, Bool.false_eq_true, Bool.false_and, ↓reduceIte, hcong_eq,
            hcReno, bind_ok, uncurry_apply_pair, hag_eq, hzw]
        | Cubic =>
          simp only [c', cb', cAlg, hz, halg, Bool.false_eq_true, Bool.false_and, ↓reduceIte, hcong_eq,
            hcCubic, bind_ok, uncurry_apply_pair, hag_eq, hzw])
  simp only [uncurry_apply_pair]
  set rowPreMask : conn.Conn B E :=
    { rowR1 with
      incarnation.congestion := c',
      incarnation.karn := { rowR1.karn with active := false },
      incarnation.ecn := { rowR1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
      incarnation.send_cold := { rowR1.send_cold with
        prev_loss_start := pls', prev_loss_end := ple',
        sack_resent := 0#u64, ep_seg_budget := 0#u64,
        ep_seg_sent := 0#u64 },
      sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 },
      incarnation.cc := { rowR1.cc with cubic := cb' } }
  have hrowR1_fields :
      (rowR1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      rowR1.rtt_config = row.rtt_config ∧
      rowR1.rtt = row.rtt ∧ rowR1.send = row.send ∧ rowR1.timers = row.timers ∧
      rowR1.karn = row.karn ∧ rowR1.ecn = row.ecn ∧ rowR1.sacked = row.sacked ∧
      rowR1.cc = row.cc := by
    dsimp only [rowR1]
    by_cases h1 : r1Hit
    · rw [ite_eq_left h1]
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact (r1_cold_mask_deferred row.retrans.r1_advised (clearLimitedTransmit row).incarnation.cold_mask).trans
        (clearLimitedTransmit_deferred row)
    · rw [ite_eq_right h1]
      exact ⟨clearLimitedTransmit_deferred row, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpm_eq : { clearLimitedTransmit row with
      incarnation.agreed := row.incarnation.agreed,
      incarnation.cold_mask := rowR1.incarnation.cold_mask,
      incarnation.congestion := c',
      incarnation.retrans := { row.retrans with
        retransmissions := rtoExpiryCount row,
        r1_advised := rowR1.retrans.r1_advised,
        negative_advice_owed := rowR1.retrans.negative_advice_owed },
      incarnation.karn := { row.karn with active := false },
      reports := rowR1.reports,
      incarnation.ecn := { row.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
      incarnation.send_cold := { (clearLimitedTransmit row).send_cold with
        prev_loss_start := pls', prev_loss_end := ple',
        sack_resent := 0#u64, ep_seg_budget := 0#u64,
        ep_seg_sent := 0#u64 },
      sacked := { row.sacked with len := 0#usize, dropped := 0#u64 },
      incarnation.cc := { row.cc with cubic := cb' } } = rowPreMask := by
    dsimp only [rowPreMask, rowR1]
    by_cases h1 : r1Hit
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
  obtain ⟨mask, hmask, hcm_eq⟩ := refresh_cold_mask_spec bR bM eR eM rowPreMask
  apply bind_exists_of_ok_gen { rowPreMask with incarnation.cold_mask := mask } (by rw [hpm_eq]; exact hmask)
  intro rowM hrowM
  have hcm_orig : (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have hpm_cm : rowPreMask.incarnation.cold_mask = rowR1.incarnation.cold_mask := rfl
    rw [hpm_cm] at hcm_eq
    exact hcm_eq.trans hrowR1_fields.1
  have hcm_iw : (mask.val &&& conn.COLD_IW.val) = (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) := by
    have hm := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of bR bM eR eM rowPreMask mask hmask
    have hpm_cm : rowPreMask.incarnation.cold_mask = rowR1.incarnation.cold_mask := rfl
    rw [hpm_cm] at hm
    refine hm.trans ?_
    have hcl := clearLimitedTransmit_iw row
    dsimp only [rowR1]
    by_cases h1 : r1Hit
    · rw [ite_eq_left h1]
      refine Eq.trans ?_ hcl
      cases row.retrans.r1_advised
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hor : ((clearLimitedTransmit row).incarnation.cold_mask ||| conn.COLD_RX).val =
            (clearLimitedTransmit row).incarnation.cold_mask.val ||| conn.COLD_RX.val := rfl
        have hrx : conn.COLD_RX.val = 2 := by simp [conn.COLD_RX]
        have hiw : conn.COLD_IW.val = 8 := by simp [conn.COLD_IW]
        rw [hor, hrx, hiw, Nat.and_or_distrib_right]
        have h28 : (2 &&& 8 : Nat) = 0 := by decide
        rw [h28, Nat.or_zero]
      · simp only [↓reduceIte]
    · rw [ite_eq_right h1]; exact hcl
  have hcfg_m : rowM.rtt_config = row.rtt_config := (congrArg conn.Conn.rtt_config hrowM).trans hrowR1_fields.2.1
  have hrtt_m : rowM.rtt = row.rtt := (congrArg conn.Conn.rtt hrowM).trans hrowR1_fields.2.2.1
  have unchangedBuffer : rowR1.send_buffer = row.send_buffer := by
    dsimp only [rowR1]
    split <;> rfl
  have buffer : rowM.send_buffer = row.send_buffer :=
    (congrArg conn.Conn.send_buffer hrowM).trans unchangedBuffer
  have hsend_m : rowM.send = row.send := (congrArg conn.Conn.send hrowM).trans hrowR1_fields.2.2.2.1
  have htim_m : rowM.timers = row.timers := (congrArg conn.Conn.timers hrowM).trans hrowR1_fields.2.2.2.2.1
  obtain ⟨rtt', retrans', htail_eq, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss, hretrans_v, estimate⟩ :=
    retransmit_rto_tail bR bM eR eM rowM row.send.una row.send.iss row.send.window now
      (congrArg (·.una) hsend_m) (congrArg (·.iss) hsend_m)
      (hcfg_m.trans hcfg) (by rw [hcfg_m]; exact hvalid) (by rw [hrtt_m]; exact hbounded)
      (by rw [hrtt_m]; exact hrto_lo) (by rw [hrtt_m]; exact hrto_hi)
  rw [hrtt_m] at hrtt_v hrtt_ss estimate
  set next' : U64 := if syn then row.send.iss else row.send.una
  set resend' : conn.Resend :=
    if (row.send.window = 0#u64) ∧ !syn ∧
       0 < row.send_buffer.len.val - (next'.val - row.send.una.val)
    then conn.Resend.First else conn.Resend.No
  have hres_m :
      (if (row.send.window = 0#u64) ∧ !syn ∧
          0 < rowM.send_buffer.len.val - (next'.val - row.send.una.val)
       then conn.Resend.First else conn.Resend.No) = resend' := by
    rw [buffer]
  refine ⟨_, htail_eq,
    Or.inr ⟨waiting, c', cb', rtt', mask, cwr_owed', red_until', pls', ple', next', resend', retrans',
     hcm_orig, hcm_iw, hrtt_bd, hrtt_v, hrtt_lo, hrtt_hi, hrtt_ss, rfl, hretrans_v,
     hprev_loss, hcc_zwp, hcc_nzwp, rfl, ?_, ?_⟩, ?_⟩
  · rw [hres_m]
    cases hrowM
    rfl
  · have sound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound
      bR bM eR eM _ _ hmask).2
    cases hrowM
    exact sound
  · exact estimate

open Classical in
theorem retransmit_timeout_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (_huna : row.send.una.val ≤ row.send.max.val)
    (_hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hcfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbounded : (RttProofs.tcp row.rtt).Bounded)
    (hrto_lo : 1000 ≤ row.rtt.rto.val) (hrto_hi : row.rtt.rto.val ≤ 60000) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let beyond : Bool := TcpLayerTier1.flightBeyondProbe row.incarnation
    let zwpAnswered : Prop :=
      row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
    let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
    let elapsed : Nat := now.val - since.val
    let r1Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val ∧ ¬ zwpAnswered
    let r2Hit : Prop := since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ elapsed ∧ ¬ zwpAnswered
    let rowR1 : conn.Conn B E :=
      if r1Hit then
        { clearLimitedTransmit row with
          incarnation.cold_mask := if row.retrans.r1_advised then (clearLimitedTransmit row).incarnation.cold_mask
            else (clearLimitedTransmit row).incarnation.cold_mask ||| conn.COLD_RX,
          incarnation.retrans := { row.retrans with
            retransmissions := rtoExpiryCount row
            r1_advised := true
            negative_advice_owed := true },
          reports :=
            match row.retrans.r1_advised, row.settings.reports with
            | false, conn.ReportSwitch.On => { row.reports with r1 := true, pending := true }
            | _, _ => row.reports }
      else { clearLimitedTransmit row with incarnation.retrans := { row.retrans with retransmissions := rtoExpiryCount row } }
    ∃ row',
      output.Conn.retransmit_timeout bR bM eR eM row now = ok row' ∧
      (r2Hit →
        (row.incarnation.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true →
          ∃ self1 b4,
            arrive.Conn.restore_time_wait bR bM eR eM rowR1 = ok self1 ∧
            conn.Conn.time_wait_due bR bM eR eM self1 now = ok b4 ∧
            (b4 = true →
              arrive.Conn.close_row bR bM eR eM
                { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } } = ok row') ∧
            (b4 = false → row' = self1)) ∧
        (row.incarnation.state = .SynReceived ∧ ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∧
          row.incarnation.opened = conn.Opened.Passive →
          arrive.Conn.listen_again bR bM eR eM rowR1 = ok row') ∧
        (¬ (row.incarnation.state = .SynReceived ∧
            ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
              row.incarnation.opened = conn.Opened.Passive)) →
          ∃ rs, conn.ReopenState.NONE = rs ∧
            row' = { rowR1 with
              incarnation.state := conn.State.Closed,
              owes := match rowR1.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true,
              incarnation.ack_owed := false,
              changed := true,
              incarnation.keep_alive_owed := conn.KeepAlive.No,
              incarnation.cold_mask := rowR1.incarnation.cold_mask &&& ~~~ (conn.COLD_DEFERRED ||| conn.COLD_IW),
              incarnation.timers := conn.Timers.NONE,
              incarnation.send := { rowR1.send with fin := conn.Fin.None },
              incarnation.retrans.first_handoff := .None,
              send_buffer := { rowR1.send_buffer with start := 0#usize, len := 0#usize },
              recv_buffer := { rowR1.recv_buffer with start := 0#usize, len := 0#usize },
              early := { rowR1.early with len := 0#usize, dropped := 0#u64 },
              sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 },
              reports := { rowR1.reports with close := conn.CloseReport.Aborted, pending := true },
              incarnation.keep_alive_at := seq.FAR,
              incarnation.user_timeout_at := seq.FAR,
              incarnation.tw_at_far := false,
              reopen := rs })) ∧
      (¬ r2Hit →
        (row.send.max = row.send.una ∧ WaitingBackoff bR bM eR eM rowR1 row' now) ∨
        (row.send.max ≠ row.send.una ∧
        ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic) (rtt' : fictionet_core.rtt.Tcp) (mask : U8)
          (cwr_owed' : Bool) (red_until' pls' ple' next' : U64) (resend' : conn.Resend) (retrans' : U64),
          (mask.val &&& conn.COLD_DEFERRED.val) = (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          (mask.val &&& conn.COLD_IW.val) = (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) ∧
          (RttProofs.tcp rtt').Bounded ∧
          rtt'.rto.val = min 60000 (2 * row.rtt.rto.val) ∧
          1000 ≤ rtt'.rto.val ∧ rtt'.rto.val ≤ 60000 ∧
          rtt'.short_syn_timeout = (row.rtt.short_syn_timeout || syn) ∧
          next' = (if syn then row.send.iss else row.send.una) ∧
          retrans'.val = min (now.val + rtt'.rto.val) seq.FAR.val ∧
          ((row.congestion.recovery = .Fast →
              pls'.val = min (row.congestion.recover.val + 1) seq.FAR.val ∧
              ple'.val = min (row.send.max.val + max row.send_cold.loss_flight.val 1) seq.FAR.val) ∧
            (row.congestion.recovery ≠ .Fast →
              pls' = row.send_cold.prev_loss_start ∧ ple' = row.send_cold.prev_loss_end)) ∧
          (zwp = true →
            (beyond = false →
              c' = { row.congestion with
                duplicate_acks := 0#u64
                recovery := .None
                recover := c'.recover } ∧ c'.recover.val = row.send.max.val - 1 ∧
              cb' = row.cc.cubic ∧
              cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
            (beyond = true →
              (row.incarnation.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
              (row.incarnation.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
              (row.settings.algorithm = .Reno →
                ∃ fl cT, congestion.flight row.send.una row.send.max = ok fl ∧
                  fl.val = row.send.max.val - row.send.una.val ∧
                  congestion.timeout row.congestion fl row.send.max
                    (row.send.una < row.send_cold.timer_resent_end) = ok cT ∧
                  c' = { cT with recovery := .None } ∧ cb' = row.cc.cubic) ∧
              (row.settings.algorithm = .Cubic →
                ∃ fl cT, congestion.flight row.send.una row.send.max = ok fl ∧
                  fl.val = row.send.max.val - row.send.una.val ∧
                  congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max
                    (row.send.una < row.send_cold.timer_resent_end) = ok (cT, cb') ∧
                  c' = { cT with recovery := .None }))) ∧
          (zwp = false →
            (row.incarnation.agreed.ecn = .On → cwr_owed' = true ∧ red_until' = row.send.max) ∧
            (row.incarnation.agreed.ecn = .Off → cwr_owed' = row.ecn.cwr_owed ∧ red_until' = row.send.max) ∧
            (row.settings.algorithm = .Reno →
              ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.timeout row.congestion fl row.send.max
                  (row.send.una < row.send_cold.timer_resent_end) = ok c' ∧
                cb' = row.cc.cubic) ∧
            (row.settings.algorithm = .Cubic →
              ∃ fl, congestion.flight row.send.una row.send.max = ok fl ∧
                fl.val = row.send.max.val - row.send.una.val ∧
                congestion.cubic_timeout row.congestion row.cc.cubic fl row.send.max
                  (row.send.una < row.send_cold.timer_resent_end) = ok (c', cb'))) ∧
          (resend' = if (row.send.window = 0#u64) ∧ !syn ∧
              0 < row.send_buffer.len.val - (next'.val - row.send.una.val)
            then conn.Resend.First else conn.Resend.No) ∧
          row' = { rowR1 with
            incarnation.cold_mask := mask,
            incarnation.resend := resend',
            incarnation.timers := { rowR1.timers with persist := seq.FAR, retransmit := retrans' },
            incarnation.send := { rowR1.send with next := next' },
            incarnation.congestion := c',
            incarnation.rtt := rtt',
            incarnation.karn := { rowR1.karn with active := false },
            incarnation.ecn := { rowR1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
            incarnation.send_cold := { rowR1.send_cold with
              prev_loss_start := pls', prev_loss_end := ple',
              sack_resent := 0#u64, ep_seg_budget := 0#u64,
              ep_seg_sent := 0#u64 },
            sacked := { rowR1.sacked with len := 0#usize, dropped := 0#u64 },
            incarnation.cc := { rowR1.cc with cubic := cb' } } ∧ ColdMaskSound row')) := by
  dsimp only
  by_cases h2 :
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let zwpAnswered : Prop :=
        row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ zwpAnswered
  · obtain ⟨row', hok, hr2⟩ := retransmit_timeout_r2 bR bM eR eM row now h2
    exact ⟨row', hok, fun _ => hr2, fun hn => absurd h2 hn⟩
  · obtain ⟨row', hok, hbo, _⟩ :=
      retransmit_timeout_backoff bR bM eR eM row now _huna _hdiff hmss hcfg hvalid hbounded hrto_lo hrto_hi h2
    exact ⟨row', hok, fun ht => absurd ht h2, fun _ => hbo⟩

/-- A due SYN retry below the counted close limit keeps the row and send
state, advances the retry count, and schedules the backed-off deadline. -/
theorem retransmit_timeout_waiting_syn_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (syn : row.send.una = row.send.iss) (noFlight : row.send.max = row.send.una)
    (beforeR2 : ¬ (row.retrans.retry_since.val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
      row.retrans.r2_syn_ms.val < seq.FAR.val ∧
      row.retrans.r2_syn_ms.val ≤ now.val - row.retrans.retry_since.val))
    (mss : row.congestion.mss.val ≤ 65535)
    (cfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                              minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config row.rtt_config).Valid)
    (bounded : (RttProofs.tcp row.rtt).Bounded)
    (floor : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok after) :
    let r1 := row.retrans.retry_since.val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val
    after.incarnation.retrans.retransmissions = rtoExpiryCount row ∧
      after.incarnation.send = row.incarnation.send ∧
      after.incarnation.state = row.incarnation.state ∧
      after.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∧
      after.incarnation.retrans.r1_advised = (if r1 then true else row.retrans.r1_advised) ∧
      after.incarnation.retrans.negative_advice_owed =
        (if r1 then true else row.retrans.negative_advice_owed) ∧
      after.reports = (if r1 then
        match row.retrans.r1_advised, row.settings.reports with
        | false, .On => { row.reports with r1 := true, pending := true }
        | _, _ => row.reports
        else row.reports) ∧
      after.incarnation.rtt.rto.val = min 60000 (2 * row.incarnation.rtt.rto.val) ∧
      after.incarnation.timers.retransmit.val =
        min (now.val + after.incarnation.rtt.rto.val) seq.FAR.val := by
  dsimp only
  have le : row.send.una.val ≤ row.send.max.val :=
    Nat.le_of_eq (congrArg UScalar.val noFlight.symm)
  have window : row.send.max.val - row.send.una.val ≤ 1073741826 := by
    rw [noFlight, Nat.sub_self]
    decide
  obtain ⟨row', result, _, backoff⟩ :=
    retransmit_timeout_spec bR bM eR eM row now le window mss cfg valid bounded floor cap
  obtain rfl := ok_inj (result.symm.trans run)
  have waiting := backoff (by
    simpa only [syn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true] using beforeR2)
  rcases waiting with ⟨_, rtt, deadline, _, doubled, _, _, _, timer, shape⟩ | ⟨conflict, _⟩
  · rcases shape with ⟨_, shape⟩ | ⟨_, _, _, _, _, _, _, _, shape⟩ <;>
      by_cases hit : row.retrans.retry_since.val < seq.FAR.val ∧
        conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val <;>
      simp only [syn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true, hit, ↓reduceIte] at shape doubled ⊢ <;>
      rw [shape] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, doubled, timer⟩
  · exact (conflict noFlight).elim

/-- Either nonclosing SYN retry keeps the oldest position and its clock while
writing the native expiry count. -/
theorem retransmit_timeout_syn_retry_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (syn : row.send.una = row.send.iss)
    (beforeR2 : ¬ (row.retrans.retry_since.val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
      row.retrans.r2_syn_ms.val < seq.FAR.val ∧
      row.retrans.r2_syn_ms.val ≤ now.val - row.retrans.retry_since.val))
    (una : row.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (mss : row.congestion.mss.val ≤ 65535)
    (cfg : row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                              minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config row.rtt_config).Valid)
    (bounded : (RttProofs.tcp row.rtt).Bounded)
    (floor : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok after) :
    after.incarnation.send.una = row.incarnation.send.una ∧
      after.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∧
      after.incarnation.retrans.retransmissions = rtoExpiryCount row := by
  obtain ⟨row', result, _, backoff⟩ :=
    retransmit_timeout_spec bR bM eR eM row now una flight mss cfg valid bounded floor cap
  obtain rfl := ok_inj (result.symm.trans run)
  have kept := backoff (by
    simpa only [syn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true] using beforeR2)
  by_cases hit : row.retrans.retry_since.val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val <;>
    simp only [syn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true, hit, ↓reduceIte] at kept
  all_goals
    rcases kept with ⟨_, _, _, _, _, _, _, _, _, shape⟩ | ⟨_, sent⟩
    · rcases shape with ⟨_, shape⟩ | ⟨_, _, _, _, _, _, _, _, shape⟩ <;>
        rw [shape] <;> exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _⟩ := sent
      rw [shape]
      exact ⟨rfl, rfl, rfl⟩

/-- The active open's counted expiry closes the row and keeps the R1 report
and advice fields written before the close. -/
theorem retransmit_timeout_active_syn_close {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (opening : row.incarnation.state = .SynSent)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (r2 : row.incarnation.retrans.r2_syn_ms.val = 180000)
    (enough : 4 ≤ (rtoExpiryCount row).val ∧
      row.incarnation.retrans.retry_since.val + 180000 ≤ now.val)
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok after) :
    after.incarnation.state = .Closed ∧ after.incarnation.timers = conn.Timers.NONE ∧
      after.incarnation.retrans.retransmissions = rtoExpiryCount row ∧
      after.incarnation.retrans.r1_advised = true ∧
      after.incarnation.retrans.negative_advice_owed = true ∧
      after.reports.close = .Aborted ∧ after.reports.pending = true ∧
      after.reports.r1 = (row.reports.r1 || (!row.incarnation.retrans.r1_advised &&
        (match row.settings.reports with | .On => true | .Off => false))) := by
  have threshold : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
  have elapsed : row.incarnation.retrans.r2_syn_ms.val ≤
      now.val - row.incarnation.retrans.retry_since.val := by rw [r2]; omega
  have limitFinite : row.incarnation.retrans.r2_syn_ms.val < seq.FAR.val := by
    rw [r2, seq_FAR_nat]
    decide
  have ordinary : row.send.una = row.send.iss := syn
  obtain ⟨row', actual, _, _, closed⟩ := retransmit_timeout_r2 bR bM eR eM row now
    (by
      have late : conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val := by
        rw [threshold]; omega
      simpa only [ordinary, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true] using
        (And.intro finite ⟨late, limitFinite, elapsed⟩))
  have same := ok_inj (actual.symm.trans run)
  subst after
  obtain ⟨_, _, closed⟩ := closed (by simp [opening])
  have advice : row.incarnation.retrans.retry_since.val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val ≤ (rtoExpiryCount row).val :=
    ⟨finite, by rw [threshold]; omega⟩
  simp only [ordinary, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true, advice] at closed
  rw [closed]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases old : row.incarnation.retrans.r1_advised <;> cases setting : row.settings.reports <;>
    simp [old, setting]

#print axioms retransmit_timeout_active_syn_close

open Classical in
/-- The actual non-closing timeout branch retains the estimator endpoints
while backing off its timeout and updating congestion and retransmission state. -/
theorem retransmit_timeout_backoff_estimate {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row result : conn.Conn B E) (now : U64)
    (una : row.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (mss : row.congestion.mss.val ≤ 65535)
    (cfg : row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config row.rtt_config).Valid)
    (bounded : (RttProofs.tcp row.rtt).Bounded)
    (floor : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (backoff : ¬ (
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let answered : Prop :=
        row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val ∧
        r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧ ¬ answered))
    (run : output.Conn.retransmit_timeout bR bM eR eM row now = ok result) :
    (RttProofs.tcp result.rtt).estimate = (RttProofs.tcp row.rtt).estimate := by
  obtain ⟨actual, selected, _, estimate⟩ :=
    retransmit_timeout_backoff bR bM eR eM row now una flight mss cfg valid bounded floor cap backoff
  rw [run] at selected
  have same := ok_inj selected
  subst actual
  exact estimate

#print axioms retransmit_timeout_backoff_estimate

#print axioms retransmit_timeout_spec

end TcpLayerTopTimersTickRto
