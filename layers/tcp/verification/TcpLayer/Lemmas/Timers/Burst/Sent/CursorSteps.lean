import TcpLayer.Lemmas.Timers.Burst.Rows
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
/-! # TcpLayerTopTimersBurstSent: the sender cursor through the other steps of sent -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-- `Conn::resent` keeps the recovery phase and the timer resend end. -/
private theorem resent_cursor_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (start text prevMax : U64)
    (h : output.Conn.resent iR iM eR eM c start text prevMax = ok c') :
    c'.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
    c'.incarnation.send_cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
    c'.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
    c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
    c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
    c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
  unfold output.Conn.resent at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;> (obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- `Conn::arm_idle` keeps the congestion state. -/
theorem arm_idle_congestion {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    row'.congestion = row.incarnation.congestion := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h; rfl

open Classical in
private theorem utDeadline_noncl {B E : Type} (row : conn.Conn B E)
    (hums : row.settings.user_timeout_ms ≠ seq.FAR)
    (hncl : row.incarnation.state ≠ .Closed) (hnli : row.incarnation.state ≠ .Listen) (hntw : row.incarnation.state ≠ .TimeWait) :
    utDeadline row =
      if row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
         row.incarnation.send.iss.val < row.incarnation.send.una.val
      then seq.FAR.val
      else if row.incarnation.send.una.val < row.incarnation.send.max.val then
        min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val then
        max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
          (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else seq.FAR.val := by
  unfold utDeadline
  rw [ite_eq_right hums]
  cases h : row.incarnation.state
  · exact absurd h hncl
  · exact absurd h hnli
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd h hntw

open Classical in
private theorem sent_idle_deadline_step {B E : Type}
    (c c_pre6 : conn.Conn B E) (now : U64)
    (hka_ms : c.incarnation.state ≠ .TimeWait → c.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ c.settings.keep_alive_ms.val)
    (hut_ms : c.incarnation.state ≠ .TimeWait → c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
    (hidle : IdleDeadlineOk c)
    (hiss : c_pre6.incarnation.send.iss = c.incarnation.send.iss)
    (huna : c_pre6.incarnation.send.una = c.incarnation.send.una)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hmax_ge : c.incarnation.send.max.val ≤ c_pre6.incarnation.send.max.val)
    (hwin : c_pre6.incarnation.send.window = c.incarnation.send.window)
    (hrtt : c_pre6.incarnation.rtt = c.incarnation.rtt)
    (hpa : c_pre6.incarnation.probe_answered = c.incarnation.probe_answered)
    (hkms : c_pre6.settings.keep_alive_ms = c.settings.keep_alive_ms)
    (hums : c_pre6.settings.user_timeout_ms = c.settings.user_timeout_ms)
    (hlh : c_pre6.incarnation.last_heard = c.incarnation.last_heard)
    (hst : c_pre6.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ c_pre6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ c_pre6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ c_pre6.incarnation.state = .LastAck))
    (hos : (c.incarnation.send.una.val < c.incarnation.send.max.val → c_pre6.incarnation.outstanding_since = c.incarnation.outstanding_since) ∧
      (c.incarnation.send.max.val ≤ c.incarnation.send.una.val → c.incarnation.send.una.val < c_pre6.incarnation.send.max.val → c_pre6.incarnation.outstanding_since = now))
    (hka_case :
      (c_pre6.incarnation.keep_alive_from = now ∧ 0 < c_pre6.incarnation.probes_unanswered.val) ∨
      (c_pre6.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ c_pre6.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        c_pre6.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        c_pre6.incarnation.last_keep_alive = c.incarnation.last_keep_alive))
    (hreach : min (kaDeadline c_pre6) (utDeadline c_pre6) < seq.FAR.val ∧
      min (kaDeadline c_pre6) (utDeadline c_pre6) ≤ now.val) :
    c.incarnation.timers.idle.val ≤ min (kaDeadline c_pre6) (utDeadline c_pre6) := by
  have hnow_lt : now.val < seq.FAR.val ∨ now.val = seq.FAR.val := by
    have : now.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
    omega
  have hrto_min : 1000 ≤ min c.incarnation.rtt.rto.val seq.FAR.val := by
    have : 1000 ≤ seq.FAR.val := by rw [far_val]; decide
    omega
  have hka_elig_imp : (match c.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false →
      (match c_pre6.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false := by
    intro h
    rcases hst with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have hcl_iff : c_pre6.incarnation.state = .Closed ↔ c.incarnation.state = .Closed := by
    rcases hst with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have hli_iff : c_pre6.incarnation.state = .Listen ↔ c.incarnation.state = .Listen := by
    rcases hst with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have htw_iff : c_pre6.incarnation.state = .TimeWait ↔ c.incarnation.state = .TimeWait := by
    rcases hst with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  -- Show both `kaDeadline c_pre6` and `utDeadline c_pre6` satisfy `> now ∨ = FAR ∨ ≥ old`.
  have hka_ok : now.val < kaDeadline c_pre6 ∨ kaDeadline c_pre6 = seq.FAR.val ∨
      kaDeadline c ≤ kaDeadline c_pre6 := by
    rcases hka_case with ⟨hkaf, hpr⟩ | ⟨hkao, hkaf, hpr, hlka⟩
    · by_cases h1 : c.settings.keep_alive_ms = seq.FAR ∨
          (match c_pre6.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false ∨
          c_pre6.incarnation.send.max ≠ c_pre6.incarnation.send.una ∨ c_pre6.incarnation.keep_alive_owed = conn.KeepAlive.Owed
      · have heq : kaDeadline c_pre6 = seq.FAR.val := by
          unfold kaDeadline; rw [hkms]; dsimp only; split_ifs <;> first | rfl | contradiction
        exact Or.inr (Or.inl heq)
      · have hge : max (min (now.val + c.settings.keep_alive_ms.val) seq.FAR.val)
                (min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val) ≤ kaDeadline c_pre6 ∧
            kaDeadline c_pre6 ≤ seq.FAR.val := by
          unfold kaDeadline; rw [hkms, hkaf, hrtt]; dsimp only
          split_ifs <;> first | contradiction | (constructor <;> omega)
        obtain ⟨hge1, hge2⟩ := hge
        have hntw_c : c.incarnation.state ≠ .TimeWait := by
          intro htw; apply h1; right; left
          have htw6 := htw_iff.mpr htw; rw [htw6]
        rcases hka_ms hntw_c with hfar | hpos
        · exact absurd (Or.inl hfar) h1
        · rcases hnow_lt with hlt | heq'
          · left; omega
          · right; left; omega
    · right; right
      by_cases h1 : c.settings.keep_alive_ms = seq.FAR ∨
          (match c_pre6.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false ∨
          c_pre6.incarnation.send.max ≠ c_pre6.incarnation.send.una ∨ c.incarnation.keep_alive_owed = conn.KeepAlive.Owed
      · have heq : kaDeadline c_pre6 = seq.FAR.val := by
          unfold kaDeadline; rw [hkms, hkao]; dsimp only; split_ifs <;> first | rfl | contradiction
        rw [heq]
        unfold kaDeadline; dsimp only
        split_ifs <;> omega
      · have h2 : ¬ (c.settings.keep_alive_ms = seq.FAR ∨
            (match c.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false ∨
            c.incarnation.send.max ≠ c.incarnation.send.una ∨ c.incarnation.keep_alive_owed = conn.KeepAlive.Owed) := by
          rintro (a | a | a | a)
          · exact h1 (Or.inl a)
          · exact h1 (Or.inr (Or.inl (hka_elig_imp a)))
          · apply h1; right; right; left
            intro heq; apply a; apply UScalar.eq_of_val_eq
            have h' := congrArg UScalar.val heq; rw [huna] at h'
            omega
          · exact h1 (Or.inr (Or.inr (Or.inr a)))
        have heq1 : kaDeadline c_pre6 =
            (if c.incarnation.last_keep_alive = seq.FAR then (if 0 < c.incarnation.probes_unanswered.val then
              max (min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val)
                  (min (c.incarnation.keep_alive_from.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
            else min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val)
            else max (if 0 < c.incarnation.probes_unanswered.val then
              max (min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val)
                  (min (c.incarnation.keep_alive_from.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
            else min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val)
              (min (c.incarnation.last_keep_alive.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)) := by
          unfold kaDeadline; rw [hkms, hkao, hkaf, hpr, hrtt, hlka]; dsimp only; split_ifs <;> first | rfl | contradiction
        have heq2 : kaDeadline c =
            (if c.incarnation.last_keep_alive = seq.FAR then (if 0 < c.incarnation.probes_unanswered.val then
              max (min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val)
                  (min (c.incarnation.keep_alive_from.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
            else min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val)
            else max (if 0 < c.incarnation.probes_unanswered.val then
              max (min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val)
                  (min (c.incarnation.keep_alive_from.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
            else min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val)
              (min (c.incarnation.last_keep_alive.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)) := by
          unfold kaDeadline; dsimp only; split_ifs <;> first | rfl | contradiction
        rw [heq1, heq2]
  have hut_ok : now.val < utDeadline c_pre6 ∨ utDeadline c_pre6 = seq.FAR.val ∨
      utDeadline c ≤ utDeadline c_pre6 := by
    by_cases hums_eq : c.settings.user_timeout_ms = seq.FAR
    · right; left; unfold utDeadline; rw [hums, ite_eq_left hums_eq]
    · by_cases hcl : c_pre6.incarnation.state = .Closed
      · right; left; unfold utDeadline; rw [hums, hcl, ite_eq_right hums_eq]
      · by_cases hli : c_pre6.incarnation.state = .Listen
        · right; left; unfold utDeadline; rw [hums, hli, ite_eq_right hums_eq]
        · by_cases htw : c_pre6.incarnation.state = .TimeWait
          · right; left; unfold utDeadline; rw [hums, htw, ite_eq_right hums_eq]
          · have hncl_c : c.incarnation.state ≠ .Closed := fun h => hcl (hcl_iff.mpr h)
            have hnli_c : c.incarnation.state ≠ .Listen := fun h => hli (hli_iff.mpr h)
            have hntw_c : c.incarnation.state ≠ .TimeWait := fun h => htw (htw_iff.mpr h)
            have hup := utDeadline_noncl c_pre6 (by rw [hums]; exact hums_eq) hcl hli htw
            have huc := utDeadline_noncl c hums_eq hncl_c hnli_c hntw_c
            rw [hwin, hpa, hiss, huna, hums, hkms, hlh, hrtt] at hup
            by_cases hzp : c.incarnation.send.window = 0#u64 ∧ c.incarnation.probe_answered = conn.Answered.Yes ∧
                c.incarnation.send.iss.val < c.incarnation.send.una.val
            · rw [ite_eq_left hzp] at hup; exact Or.inr (Or.inl hup)
            · rw [ite_eq_right hzp] at hup huc
              by_cases hgt : c.incarnation.send.una.val < c_pre6.incarnation.send.max.val
              · rw [ite_eq_left hgt] at hup
                by_cases hcm : c.incarnation.send.una.val < c.incarnation.send.max.val
                · rw [ite_eq_left hcm] at huc
                  right; right; rw [hup, huc, hos.1 hcm]
                · rw [hos.2 (by omega) hgt] at hup
                  rw [hup]
                  rcases hut_ms hntw_c with hfar | hpos
                  · exact absurd hfar hums_eq
                  · rcases hnow_lt with hlt | heq
                    · left; omega
                    · right; left; omega
              · rw [ite_eq_right hgt] at hup
                have hcm_f : ¬ (c.incarnation.send.una.val < c.incarnation.send.max.val) := by omega
                rw [ite_eq_right hcm_f] at huc
                by_cases hka2 : c.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c_pre6.incarnation.probes_unanswered.val
                · rw [ite_eq_left hka2] at hup
                  rcases hka_case with ⟨hkaf, _⟩ | ⟨_, hkaf, hpr, _⟩
                  · rw [hkaf] at hup
                    rw [hup]
                    rcases hnow_lt with hlt | heq
                    · left; omega
                    · right; left; omega
                  · rw [hkaf] at hup
                    have hka2_c : c.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.incarnation.probes_unanswered.val := by
                      rw [← hpr]; exact hka2
                    rw [ite_eq_left hka2_c] at huc
                    right; right; rw [hup, huc]
                · rw [ite_eq_right hka2] at hup; exact Or.inr (Or.inl hup)
  rw [hidle.1]
  have h1 := hidle.2.1
  have h2 := hidle.2.2.1
  rcases hka_ok with hk | hk | hk <;> rcases hut_ok with hu | hu | hu
  all_goals omega

private theorem synUnsentBit_le_sent {B E : Type} (c self6 : conn.Conn B E)
    (hisn : self6.incarnation.isn = c.incarnation.isn) (hiss : self6.incarnation.send.iss = c.incarnation.send.iss)
    (hiss_max : c.incarnation.send.iss.val ≤ c.incarnation.send.max.val)
    (hmax_ge : c.incarnation.send.max.val ≤ self6.incarnation.send.max.val)
    (hst : self6.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self6.incarnation.state = .LastAck)) :
    synUnsentBit self6 ≤ synUnsentBit c := by
  unfold synUnsentBit
  rw [hisn, hiss]
  cases c.incarnation.isn with
  | Seated => exact le_refl _
  | Due =>
    cases hst6 : self6.incarnation.state <;> try exact Nat.zero_le _
    all_goals (
      have hc_st : c.incarnation.state = self6.incarnation.state := by
        rcases hst with h | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h.symm
        all_goals (rw [h2] at hst6; cases hst6)
      rw [hc_st, hst6]
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h2; apply UScalar.eq_of_val_eq
        have heq := congrArg UScalar.val h1; omega
      · exact Nat.zero_le _
      · exact le_refl _)

private theorem rowSendProgress_lt_of_same_next {B E : Type} (c self6 : conn.Conn B E)
    (hsyn : synUnsentBit self6 ≤ synUnsentBit c)
    (hnx : self6.incarnation.send.next.val = c.incarnation.send.next.val)
    (hres : resendRank self6 ≤ resendRank c)
    (hka : (match self6.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0) ≤
           (match c.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0))
    (hao : (if self6.incarnation.ack_owed = true then 1 else 0) ≤ (if c.incarnation.ack_owed = true then 1 else 0))
    (hlt : resendRank self6 < resendRank c ∨
           (match self6.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0) <
             (match c.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0) ∨
           (if self6.incarnation.ack_owed = true then 1 else 0) < (if c.incarnation.ack_owed = true then 1 else 0)) :
    rowSendProgress self6 < rowSendProgress c := by
  unfold rowSendProgress; rw [hnx]
  have h1 : synUnsentBit self6 * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) ≤
      synUnsentBit c * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) := Nat.mul_le_mul_right _ hsyn
  cases hka1 : c.incarnation.keep_alive_owed <;> cases hka2 : self6.incarnation.keep_alive_owed <;>
    cases hao1 : c.incarnation.ack_owed <;> cases hao2 : self6.incarnation.ack_owed <;>
    simp only [hka1, hka2, hao1, hao2] at hka hao hlt ⊢ <;> omega

def SendResendFrame {B E : Type} (before after : conn.Conn B E) (plan : output.Plan) : Prop :=
  (after.incarnation.resend = before.incarnation.resend ∧ after.incarnation.send_cold.rxt = before.incarnation.send_cold.rxt ∧
    before.incarnation.ack_owed = true ∧ plan.flags = arrive.ACK ∧ plan.text = 0#u64) ∨
  ((before.incarnation.resend = .No → after.incarnation.resend = .No) ∧
    (before.incarnation.resend = .First → after.incarnation.resend = .No) ∧
    (before.incarnation.resend = .Lost → after.incarnation.resend = .No ∨
      (after.incarnation.resend = .Lost ∧ plan.text ≠ 0#u64 ∧
        (before.incarnation.send_cold.rxt.val < plan.seq.val + plan.text.val →
          after.incarnation.send_cold.rxt.val = plan.seq.val + plan.text.val) ∧
        before.incarnation.send_cold.ep_seg_sent.val + 1 < before.incarnation.send_cold.ep_seg_budget.val ∧
        plan.seq.val < before.incarnation.send.max.val)) ∧
    ((after.incarnation.send_cold.rxt = before.incarnation.send_cold.rxt ∧
        (plan.text = 0#u64 ∨ before.incarnation.send.max.val ≤ plan.seq.val ∨
          before.incarnation.resend = .No)) ∨
      (after.incarnation.send_cold.rxt.val = plan.seq.val + plan.text.val ∧
        plan.seq.val < before.incarnation.send.max.val ∧ plan.text ≠ 0#u64 ∧
        before.incarnation.resend ≠ .No)))

theorem sent_final_progress {B E : Type}
    (now : U64) (c self6 c1 : conn.Conn B E) (built : output.Built)
    (next1 max1 end1 : U64) (syn_fin : U8)
    (hsyn_fin : syn_fin = (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)))
    (hnext_lt : c.incarnation.send.next.val < seq.LIMIT.val)
    (hmax_lt : c.incarnation.send.max.val < seq.LIMIT.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hidle : IdleDeadlineOk c)
    (hpf : PlanFacts c built.plan)
    (htail_eq : probeAnsBit c1 = probeAnsBit self6 ∧ tickingCount now c1 = tickingCount now self6 ∧
      resetBit c1 = resetBit self6 ∧ rowSendProgress c1 = rowSendProgress self6)
    (hpa_eq : self6.incarnation.probe_answered = c.incarnation.probe_answered)
    (hcm_eq : (self6.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (htw_eq : self6.incarnation.timers.time_wait = c.incarnation.timers.time_wait)
    (hreo_eq : self6.reopen = c.reopen)
    (htw_far_eq : self6.incarnation.tw_at_far = c.incarnation.tw_at_far)
    (hst_rel : self6.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self6.incarnation.state = .LastAck))
    (f_ret : timerReached self6.incarnation.timers.retransmit now ≤ timerReached c.incarnation.timers.retransmit now)
    (f_id : timerReached self6.incarnation.timers.idle now ≤ timerReached c.incarnation.timers.idle now)
    (hack_t : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      self6.incarnation.ack_owed = false ∧ self6.incarnation.timers.ack = seq.FAR)
    (hack_f : (built.plan.flags &&& arrive.ACK) = 0#u8 →
      self6.incarnation.ack_owed = c.incarnation.ack_owed ∧ self6.incarnation.timers.ack = c.incarnation.timers.ack)
    (hrst_f : self6.reset = c.reset)
    (hisn_f : self6.incarnation.isn = c.incarnation.isn)
    (hiss_f : self6.incarnation.send.iss = c.incarnation.send.iss)
    (hmax_f : self6.incarnation.send.max = max1)
    (hnext_f : self6.incarnation.send.next = next1)
    (hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (hnext1_v : next1.val =
      if end1 = built.plan.seq then c.incarnation.send.next.val else max end1.val c.incarnation.send.next.val)
    (hend1_v : end1.val = built.plan.seq.val + built.plan.text.val +
      (if (syn_fin &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if (syn_fin &&& arrive.FIN) != 0#u8 then 1 else 0))
    (resendFrame : SendResendFrame c self6 built.plan)
    (hka_disj : self6.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
      (c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ self6.incarnation.keep_alive_owed = conn.KeepAlive.No))
    (hka_clear : c.incarnation.idle = .On →
      built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8 →
      self6.incarnation.keep_alive_owed = conn.KeepAlive.No) :
    rowBurstLt now c c1 := by
  have hpa_final : probeAnsBit c1 = probeAnsBit c := by
    rw [htail_eq.1]; simp [probeAnsBit, hpa_eq, hreo_eq]
  have htc_le : tickingCount now c1 ≤ tickingCount now c := by
    rw [htail_eq.2.1]
    unfold tickingCount
    rw [hcm_eq]
    split
    · exact le_refl _
    · have htw_far_le : (match self6.incarnation.state with
          | .TimeWait => if self6.incarnation.timers.time_wait = seq.FAR ∧ self6.incarnation.tw_at_far = true ∧ now = seq.FAR then 1 else 0
          | _ => 0) ≤
          (match c.incarnation.state with
          | .TimeWait => if c.incarnation.timers.time_wait = seq.FAR ∧ c.incarnation.tw_at_far = true ∧ now = seq.FAR then 1 else 0
          | _ => 0) := by
        rw [htw_eq, htw_far_eq]
        rcases hst_rel with h | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h]
        · rw [h2]; exact Nat.zero_le _
        · rw [h2]; exact Nat.zero_le _
        · rw [h2]; exact Nat.zero_le _
      have hack_le : timerReached self6.incarnation.timers.ack now ≤ timerReached c.incarnation.timers.ack now := by
        by_cases hfl : (built.plan.flags &&& arrive.ACK) = 0#u8
        · rw [(hack_f hfl).2]
        · rw [(hack_t hfl).2, timerReached_far]; exact Nat.zero_le _
      have hlive_le : (match self6.incarnation.state with | conn.State.Closed => 0 | _ => 1) ≤
          (match c.incarnation.state with | conn.State.Closed => 0 | _ => 1) := by
        rcases hst_rel with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h]
        · rw [h1, h2]
        · rw [h1, h2]
        · rw [h1, h2]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (by rw [htw_eq]) htw_far_le) f_id) f_ret) hack_le) hlive_le
  by_cases htc_lt : tickingCount now c1 < tickingCount now c
  · exact Or.inr ⟨hpa_final, Or.inl htc_lt⟩
  have htc_eq : tickingCount now c1 = tickingCount now c := Nat.le_antisymm htc_le (Nat.not_lt.mp htc_lt)
  have hrst_eq : resetBit c1 = resetBit c := by rw [htail_eq.2.2.1]; unfold resetBit; rw [hrst_f]
  refine Or.inr ⟨hpa_final, Or.inr ⟨htc_eq, Or.inr ⟨hrst_eq, ?_⟩⟩⟩
  rw [htail_eq.2.2.2]
  have hsyn_le : synUnsentBit self6 ≤ synUnsentBit c :=
    synUnsentBit_le_sent c self6 hisn_f hiss_f (le_trans hiss_next hnext_max)
      (by rw [hmax_f, hmax1_v]; exact Nat.le_max_right _ _) hst_rel
  have hao6_le : (if self6.incarnation.ack_owed = true then 1 else 0) ≤ (if c.incarnation.ack_owed = true then 1 else 0) := by
    by_cases hfl : (built.plan.flags &&& arrive.ACK) = 0#u8
    · rw [(hack_f hfl).1]
    · rw [(hack_t hfl).1]; simp
  have hkao6_le : (match self6.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0) ≤
      (match c.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0) := by
    rcases hka_disj with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2]; decide
  by_cases hnx_gt : c.incarnation.send.next.val < next1.val
  · exact TcpLayerTopTimersBurstRows.rowSendProgress_lt_of_next_lt c self6 hsyn_le
      (by rw [hnext_f, Nat.min_eq_left (le_of_lt hnext_lt)]; exact lt_min hnx_gt hnext_lt)
  have hnx_eq : self6.incarnation.send.next.val = c.incarnation.send.next.val := by
    rw [hnext_f]
    refine Nat.le_antisymm (Nat.not_lt.mp hnx_gt) ?_
    rw [hnext1_v]
    split
    · exact le_rfl
    · exact Nat.le_max_right _ _
  rcases resendFrame with ⟨kept, cursor, owed, ack, -⟩ | ⟨hres_no, hres_first, hres_lost, -⟩
  · have keptRank : resendRank self6 = resendRank c := by
      unfold resendRank
      rw [kept, cursor]
    have cleared : self6.incarnation.ack_owed = false := (hack_t (by rw [ack]; unfold arrive.ACK; decide)).1
    exact rowSendProgress_lt_of_same_next c self6 hsyn_le hnx_eq (le_of_eq keptRank)
      hkao6_le hao6_le (Or.inr (Or.inr (by rw [cleared, owed]; decide)))
  rcases hpf.progress with ⟨hend_gt, occupies⟩ | hfirst | ⟨hlost, hrxt_lt, hend_le⟩ | ⟨hka_ow, hsq_lt, htx0, hfin0, _, _, hntw⟩ | ⟨hao_t, hack_ne, htx0⟩
  · exfalso
    rw [← hsyn_fin] at hend_gt occupies
    have hlt1 : c.incarnation.send.next.val < end1.val := by rw [hend1_v]; exact hend_gt
    have used : end1 ≠ built.plan.seq := by
      intro same
      have diff : built.plan.seq.val < end1.val := by rw [hend1_v]; exact occupies
      rw [same] at diff
      exact Nat.lt_irrefl _ diff
    have hle1 : end1.val ≤ next1.val := by
      rw [hnext1_v, ite_eq_right used]
      exact Nat.le_max_left _ _
    exact hnx_gt (lt_of_lt_of_le hlt1 hle1)
  · have hrr : resendRank self6 < resendRank c := by unfold resendRank; rw [hres_first hfirst, hfirst]; simp
    exact rowSendProgress_lt_of_same_next c self6 hsyn_le hnx_eq (le_of_lt hrr) hkao6_le hao6_le (Or.inl hrr)
  · have hrr : resendRank self6 < resendRank c := by
      rcases hres_lost hlost with hno | ⟨hlo, _, hrxt_eq, _⟩
      · unfold resendRank; rw [hno, hlost]; simp
      · unfold resendRank; rw [hlo, hlost, hrxt_eq hrxt_lt]; dsimp only; omega
    exact rowSendProgress_lt_of_same_next c self6 hsyn_le hnx_eq (le_of_lt hrr) hkao6_le hao6_le (Or.inl hrr)
  · have hon : c.incarnation.idle = .On := hidle.2.2.2 hntw hka_ow
    have hkao_no : self6.incarnation.keep_alive_owed = .No := hka_clear hon ⟨hsq_lt, htx0, hfin0⟩
    have hrr_le : resendRank self6 ≤ resendRank c := by
      cases hc_r : c.incarnation.resend with
      | No => unfold resendRank; rw [hres_no hc_r, hc_r]
      | First => unfold resendRank; rw [hres_first hc_r, hc_r]; simp
      | Lost =>
        rcases hres_lost hc_r with hno | ⟨_, hne0, _⟩
        · unfold resendRank; rw [hno, hc_r]; simp
        · exact absurd htx0 hne0
    exact rowSendProgress_lt_of_same_next c self6 hsyn_le hnx_eq hrr_le hkao6_le hao6_le
      (Or.inr (Or.inl (by rw [hkao_no, hka_ow]; decide)))
  · have hao_f : self6.incarnation.ack_owed = false := (hack_t hack_ne).1
    have hrr_le : resendRank self6 ≤ resendRank c := by
      cases hc_r : c.incarnation.resend with
      | No => unfold resendRank; rw [hres_no hc_r, hc_r]
      | First => unfold resendRank; rw [hres_first hc_r, hc_r]; simp
      | Lost =>
        rcases hres_lost hc_r with hno | ⟨_, hne0, _⟩
        · unfold resendRank; rw [hno, hc_r]; simp
        · exact absurd htx0 hne0
    exact rowSendProgress_lt_of_same_next c self6 hsyn_le hnx_eq hrr_le hkao6_le hao6_le
      (Or.inr (Or.inr (by rw [hao_f, hao_t]; decide)))

/-- The tail of `output.Conn.sent` (timer settle, Nagle, `owes`) changes only `owes` and the timers. -/
theorem sent_tail_shape {B E : Type}
    (self6 self7 self8 c1 : conn.Conn B E) (tc2 b_mt : Bool) (unsent_v : U64)
    (hs7 : (if tc2 then do
        let t1 ← conn.Timers.settle self6.incarnation.timers
        ok { self6 with incarnation.timers := t1 }
      else ok self6) = ok self7)
    (hs8 : (if unsent_v > 0#u64 then do
        let (n1, b8) ← match self7.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)
        let b9 ← seq.reached self7.incarnation.timers.persist self7.now
        ok ({ self7 with settings.nagle := n1 }, (((unsent_v >= self7.incarnation.agreed.send_mss) || b8) || (self7.incarnation.send.next = self7.incarnation.send.una)) || b9)
      else ok (self7, false)) = ok (self8, b_mt))
    (h : (do
      let (f1, b8) ← match self8.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self8.incarnation.send.fin, false)
      let (r6, b9) ← match self8.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ← match self8.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r7, b11) ← match self8.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self8.reset, false)
      if ((((((¬ self8.incarnation.ack_owed) && (¬ b_mt)) && b8) && b9) && (¬ b10)) && b11) && (self8.incarnation.send.next != self8.incarnation.send.iss)
      then ok { self8 with owes := false, incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }
      else ok { self8 with incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }) = ok c1) :
    c1 = { self7 with owes := c1.owes } ∧ self7 = { self6 with incarnation.timers := self7.incarnation.timers } ∧
    self7.incarnation.timers.time_wait = self6.incarnation.timers.time_wait ∧ self7.incarnation.timers.idle = self6.incarnation.timers.idle ∧
    self7.incarnation.timers.retransmit = self6.incarnation.timers.retransmit ∧ self7.incarnation.timers.ack = self6.incarnation.timers.ack := by
  have hs7_f : self7 = { self6 with incarnation.timers := self7.incarnation.timers } ∧
      self7.incarnation.timers.time_wait = self6.incarnation.timers.time_wait ∧
      self7.incarnation.timers.idle = self6.incarnation.timers.idle ∧
      self7.incarnation.timers.retransmit = self6.incarnation.timers.retransmit ∧
      self7.incarnation.timers.ack = self6.incarnation.timers.ack := by
    split at hs7
    · obtain ⟨t1, ht1, hs7⟩ := bind_ok_inv hs7; obtain rfl := ok_inj hs7
      unfold conn.Timers.settle at ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain rfl := ok_inj ht1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain rfl := ok_inj hs7; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hs8_eq : self8 = self7 := by
    split at hs8
    · obtain ⟨⟨n1, _⟩, hn1, hs8⟩ := bind_ok_inv hs8; simp only [uncurry_apply_pair] at hs8
      have hn1_eq : n1 = self7.settings.nagle := by
        cases hn : self7.settings.nagle <;> rw [hn] at hn1 <;> exact (Prod.mk.inj (ok_inj hn1)).1.symm
      obtain ⟨_, _, hs8⟩ := bind_ok_inv hs8
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs8); rw [hn1_eq]
    · exact (Prod.mk.inj (ok_inj hs8)).1.symm
  obtain ⟨⟨f1, _⟩, hf1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hf1_eq : f1 = self8.incarnation.send.fin := by
    cases hf : self8.incarnation.send.fin <;> rw [hf] at hf1 <;> exact (Prod.mk.inj (ok_inj hf1)).1.symm
  obtain ⟨⟨r6, _⟩, hr6, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr6_eq : r6 = self8.incarnation.resend := by
    cases hr : self8.incarnation.resend <;> rw [hr] at hr6 <;> exact (Prod.mk.inj (ok_inj hr6)).1.symm
  obtain ⟨⟨ka1, _⟩, hka1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hka1_eq : ka1 = self8.incarnation.keep_alive_owed := by
    cases hk : self8.incarnation.keep_alive_owed <;> rw [hk] at hka1 <;> exact (Prod.mk.inj (ok_inj hka1)).1.symm
  obtain ⟨⟨r7, _⟩, hr7, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr7_eq : r7 = self8.reset := by
    cases hr : self8.reset <;> rw [hr] at hr7 <;> exact (Prod.mk.inj (ok_inj hr7)).1.symm
  have hc1_eq : c1 = { self7 with owes := c1.owes } := by
    split at h <;> (obtain rfl := ok_inj h; rw [hr6_eq, hka1_eq, hf1_eq, hr7_eq, hs8_eq])
  exact ⟨hc1_eq, hs7_f⟩

theorem sent_tail_burst_eq {B E : Type}
    (now : U64) (self6 self7 self8 c1 : conn.Conn B E) (tc2 b_mt : Bool) (unsent_v : U64)
    (hs7 : (if tc2 then do
        let t1 ← conn.Timers.settle self6.incarnation.timers
        ok { self6 with incarnation.timers := t1 }
      else ok self6) = ok self7)
    (hs8 : (if unsent_v > 0#u64 then do
        let (n1, b8) ← match self7.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)
        let b9 ← seq.reached self7.incarnation.timers.persist self7.now
        ok ({ self7 with settings.nagle := n1 }, (((unsent_v >= self7.incarnation.agreed.send_mss) || b8) || (self7.incarnation.send.next = self7.incarnation.send.una)) || b9)
      else ok (self7, false)) = ok (self8, b_mt))
    (h : (do
      let (f1, b8) ← match self8.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self8.incarnation.send.fin, false)
      let (r6, b9) ← match self8.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ← match self8.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r7, b11) ← match self8.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self8.reset, false)
      if ((((((¬ self8.incarnation.ack_owed) && (¬ b_mt)) && b8) && b9) && (¬ b10)) && b11) && (self8.incarnation.send.next != self8.incarnation.send.iss)
      then ok { self8 with owes := false, incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }
      else ok { self8 with incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }) = ok c1) :
    probeAnsBit c1 = probeAnsBit self6 ∧
    tickingCount now c1 = tickingCount now self6 ∧
    resetBit c1 = resetBit self6 ∧
    rowSendProgress c1 = rowSendProgress self6 := by
  obtain ⟨hc1_eq, hs7_e, h_tw, h_id, h_re, h_ack⟩ :=
    sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
  exact burst_fields_congr now c1 self6
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e, h_tw]) (by rw [hc1_eq, hs7_e, h_id])
    (by rw [hc1_eq, hs7_e, h_re]) (by rw [hc1_eq, hs7_e, h_ack])
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e])

theorem sent_pre6_bridge {B E : Type}
    (now pers1 : U64) (c_tup self6_cold self5 : conn.Conn B E)
    (htup_all :
      c_tup.incarnation.state = self5.incarnation.state ∧ c_tup.incarnation.ack_owed = self5.incarnation.ack_owed ∧
      c_tup.incarnation.resend = self5.incarnation.resend ∧ c_tup.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
      c_tup.incarnation.send = self5.incarnation.send ∧ c_tup.incarnation.rtt = self5.incarnation.rtt ∧ c_tup.incarnation.isn = self5.incarnation.isn ∧
      c_tup.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
      (c_tup.incarnation.probe_answered = self5.incarnation.probe_answered ∨
        (self5.incarnation.probe_answered = conn.Answered.Yes ∧ c_tup.incarnation.probe_answered = conn.Answered.No)) ∧
      c_tup.reset = self5.reset ∧ c_tup.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧
      c_tup.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧ c_tup.incarnation.last_heard = self5.incarnation.last_heard ∧
      c_tup.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧ c_tup.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧
      c_tup.reopen = self5.reopen ∧ c_tup.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
      (c_tup.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
        c_tup.incarnation.tw_at_far = self5.incarnation.tw_at_far) ∧ c_tup.incarnation.timers.ack = self5.incarnation.timers.ack ∧
      c_tup.incarnation.timers.idle = self5.incarnation.timers.idle ∧
      (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      timerReached c_tup.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now ∧
      c_tup.incarnation.last_keep_alive = self5.incarnation.last_keep_alive)
    (hs6_cold_f :
      self6_cold = { c_tup with
        incarnation.cold_mask := self6_cold.incarnation.cold_mask,
        incarnation.probe_answered := self6_cold.incarnation.probe_answered, incarnation.retrans := self6_cold.incarnation.retrans,
        incarnation.ecn := self6_cold.incarnation.ecn, incarnation.send_cold := self6_cold.incarnation.send_cold } ∧
      self6_cold.incarnation.send_cold.rxt = c_tup.incarnation.send_cold.rxt ∧
      (self6_cold.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (self6_cold.incarnation.probe_answered = c_tup.incarnation.probe_answered ∨
        (c_tup.incarnation.probe_answered = conn.Answered.Yes ∧ self6_cold.incarnation.probe_answered = conn.Answered.No))) :
    let c_pre6 : conn.Conn B E := { self6_cold with incarnation.timers := { self6_cold.incarnation.timers with persist := pers1 } }
    c_pre6.incarnation.state = self5.incarnation.state ∧ c_pre6.incarnation.ack_owed = self5.incarnation.ack_owed ∧
    c_pre6.incarnation.resend = self5.incarnation.resend ∧ c_pre6.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
    c_pre6.incarnation.send = self5.incarnation.send ∧ c_pre6.incarnation.rtt = self5.incarnation.rtt ∧ c_pre6.incarnation.isn = self5.incarnation.isn ∧
    c_pre6.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
    (c_pre6.incarnation.probe_answered = self5.incarnation.probe_answered ∨
      (self5.incarnation.probe_answered = conn.Answered.Yes ∧ c_pre6.incarnation.probe_answered = conn.Answered.No)) ∧
    c_pre6.reset = self5.reset ∧ c_pre6.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧
    c_pre6.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧ c_pre6.incarnation.last_heard = self5.incarnation.last_heard ∧
    c_pre6.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧ c_pre6.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧
    c_pre6.reopen = self5.reopen ∧ c_pre6.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
    c_pre6.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧ c_pre6.incarnation.timers.ack = self5.incarnation.timers.ack ∧
    c_pre6.incarnation.timers.idle = self5.incarnation.timers.idle ∧
    (c_pre6.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    timerReached c_pre6.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now ∧
    c_pre6.incarnation.last_keep_alive = self5.incarnation.last_keep_alive := by
  obtain ⟨ts_st, ts_ao, ts_res, ts_kao, ts_snd, ts_rtt, ts_isn, ts_pr, ts_pa, ts_rst,
    ts_kms, ts_ums, ts_lh, ts_kaf, ts_os, ts_reo, ts_rxt, ⟨ts_tw, _⟩, ts_ack, ts_id, ts_cm, ts_ret, ts_lka⟩ := htup_all
  obtain ⟨hc6_eq, hc6_rxt, hc6_cm, hc6_pa⟩ := hs6_cold_f
  dsimp only
  refine ⟨by rw [hc6_eq]; exact ts_st, by rw [hc6_eq]; exact ts_ao, by rw [hc6_eq]; exact ts_res,
    by rw [hc6_eq]; exact ts_kao, by rw [hc6_eq]; exact ts_snd, by rw [hc6_eq]; exact ts_rtt,
    by rw [hc6_eq]; exact ts_isn, by rw [hc6_eq]; exact ts_pr, ?_, by rw [hc6_eq]; exact ts_rst,
    by rw [hc6_eq]; exact ts_kms, by rw [hc6_eq]; exact ts_ums, by rw [hc6_eq]; exact ts_lh,
    by rw [hc6_eq]; exact ts_kaf, by rw [hc6_eq]; exact ts_os, by rw [hc6_eq]; exact ts_reo,
    hc6_rxt.trans ts_rxt, by rw [hc6_eq]; exact ts_tw, by rw [hc6_eq]; exact ts_ack,
    by rw [hc6_eq]; exact ts_id, hc6_cm.trans ts_cm, by rw [hc6_eq]; exact ts_ret,
    by rw [hc6_eq]; exact ts_lka⟩
  rcases hc6_pa with h1 | ⟨h1, h2⟩
  · rw [h1]; exact ts_pa
  · rcases ts_pa with h3 | ⟨_, h4⟩
    · exact Or.inr ⟨h3.symm.trans h1, h2⟩
    · rw [h4] at h1; cases h1

theorem sent_step6_idle {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now next1 max1 end1 : U64) (idle : Bool)
    (c self2 self3 self5 c_pre6 self6 : conn.Conn B E) (built : output.Built)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
    (hka_ms : c.incarnation.state ≠ .TimeWait → c.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ c.settings.keep_alive_ms.val)
    (hut_ms : c.incarnation.state ≠ .TimeWait → c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val)
    (hidle : IdleDeadlineOk c)
    (hpf : PlanFacts c built.plan)
    (hidle_iff : idle = true ↔ c.incarnation.idle = conn.Idle.On)
    (hs2_idle : c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self2.incarnation.last_keep_alive = c.incarnation.last_keep_alive)) ∧
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since))
    (hs3_st : self3.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck))
    (hend1_ne : end1 ≠ built.plan.seq ↔ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8))
    (hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (hpa_eq : c_pre6.incarnation.probe_answered = c.incarnation.probe_answered)
    (cp_st : c_pre6.incarnation.state = self5.incarnation.state) (cp_ao : c_pre6.incarnation.ack_owed = self5.incarnation.ack_owed)
    (cp_res : c_pre6.incarnation.resend = self5.incarnation.resend) (cp_kao : c_pre6.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed)
    (cp_snd : c_pre6.incarnation.send = self5.incarnation.send) (cp_rtt : c_pre6.incarnation.rtt = self5.incarnation.rtt)
    (cp_isn : c_pre6.incarnation.isn = self5.incarnation.isn) (cp_pr : c_pre6.incarnation.probes_unanswered = self5.incarnation.probes_unanswered)
    (cp_rst : c_pre6.reset = self5.reset) (cp_kms : c_pre6.settings.keep_alive_ms = self5.settings.keep_alive_ms)
    (cp_ums : c_pre6.settings.user_timeout_ms = self5.settings.user_timeout_ms) (cp_lh : c_pre6.incarnation.last_heard = self5.incarnation.last_heard)
    (cp_kaf : c_pre6.incarnation.keep_alive_from = self5.incarnation.keep_alive_from) (cp_os : c_pre6.incarnation.outstanding_since = self5.incarnation.outstanding_since)
    (cp_reo : c_pre6.reopen = self5.reopen) (cp_rxt : c_pre6.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt)
    (cp_tw : c_pre6.incarnation.timers.time_wait = self5.incarnation.timers.time_wait) (cp_ack : c_pre6.incarnation.timers.ack = self5.incarnation.timers.ack)
    (cp_id : c_pre6.incarnation.timers.idle = self5.incarnation.timers.idle)
    (cp_cm : (c_pre6.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (cp_ret : timerReached c_pre6.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now)
    (cp_lka : c_pre6.incarnation.last_keep_alive = self5.incarnation.last_keep_alive)
    (s5_st : self5.incarnation.state = self3.incarnation.state) (s5_kao : self5.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed)
    (s5_kaf : self5.incarnation.keep_alive_from = self2.incarnation.keep_alive_from) (s5_os : self5.incarnation.outstanding_since = self2.incarnation.outstanding_since)
    (s5_pr : self5.incarnation.probes_unanswered = self2.incarnation.probes_unanswered)
    (s5_iss : self5.incarnation.send.iss = c.incarnation.send.iss) (s5_una : self5.incarnation.send.una = c.incarnation.send.una)
    (_s5_nxt : self5.incarnation.send.next = next1) (s5_max : self5.incarnation.send.max = max1) (s5_win : self5.incarnation.send.window = c.incarnation.send.window)
    (s5_rtt : self5.incarnation.rtt = c.incarnation.rtt) (s5_kms : self5.settings.keep_alive_ms = c.settings.keep_alive_ms)
    (s5_ums : self5.settings.user_timeout_ms = c.settings.user_timeout_ms) (s5_lh : self5.incarnation.last_heard = c.incarnation.last_heard)
    (s5_ret : self5.incarnation.timers.retransmit = c.incarnation.timers.retransmit) (s5_id : self5.incarnation.timers.idle = c.incarnation.timers.idle)
    (s5_cm : (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (s5_lka : self5.incarnation.last_keep_alive = self2.incarnation.last_keep_alive)
    (hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6) :
    self6.incarnation.state = self5.incarnation.state ∧ self6.incarnation.ack_owed = self5.incarnation.ack_owed ∧
    self6.incarnation.resend = self5.incarnation.resend ∧ self6.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
    self6.incarnation.send = self5.incarnation.send ∧ self6.incarnation.isn = self5.incarnation.isn ∧
    self6.incarnation.probe_answered = c.incarnation.probe_answered ∧ self6.reset = self5.reset ∧
    self6.reopen = self5.reopen ∧ self6.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
    self6.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧ self6.incarnation.timers.ack = self5.incarnation.timers.ack ∧
    (self6.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    timerReached self6.incarnation.timers.retransmit now ≤ timerReached c.incarnation.timers.retransmit now ∧
    timerReached self6.incarnation.timers.idle now ≤ timerReached c.incarnation.timers.idle now := by
  cases idle with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op; obtain rfl := ok_inj hs6_op
    exact ⟨cp_st, cp_ao, cp_res, cp_kao, cp_snd, cp_isn, hpa_eq, cp_rst, cp_reo, cp_rxt,
      cp_tw, cp_ack, cp_cm.trans s5_cm, by rw [← s5_ret]; exact cp_ret, by rw [cp_id, s5_id]⟩
  | true =>
    have hon : c.incarnation.idle = .On := hidle_iff.1 rfl
    simp only [↓reduceIte] at hs6_op
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, _, _, a17, _, _⟩ :=
      arm_idle_spec iR iM eR eM c_pre6 self6 hs6_op
    have hid_le : timerReached self6.incarnation.timers.idle now ≤ timerReached c.incarnation.timers.idle now := by
      by_cases hreach : self6.incarnation.timers.idle.val < seq.FAR.val ∧ self6.incarnation.timers.idle.val ≤ now.val
      · have hle_c : c.incarnation.timers.idle.val ≤ self6.incarnation.timers.idle.val := by
          rw [a17]
          obtain ⟨⟨hka_t, hka_f⟩, hos_t, hos_f⟩ := hs2_idle hon
          have hos_pair : (c.incarnation.send.una.val < c.incarnation.send.max.val → c_pre6.incarnation.outstanding_since = c.incarnation.outstanding_since) ∧
              (c.incarnation.send.max.val ≤ c.incarnation.send.una.val → c.incarnation.send.una.val < c_pre6.incarnation.send.max.val →
                c_pre6.incarnation.outstanding_since = now) := by
            refine ⟨fun hcm => ?_, fun hle hgt => ?_⟩
            · rw [cp_os, s5_os]
              exact hos_f (by rintro ⟨_, heq⟩; have := congrArg UScalar.val heq; omega)
            · rw [cp_os, s5_os]
              have hmeq : c.incarnation.send.max = c.incarnation.send.una := UScalar.eq_of_val_eq (by omega)
              have hocc : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
                by_contra hno; push Not at hno
                have : end1 = built.plan.seq := by
                  by_contra hne; exact absurd (hend1_ne.1 hne) (by push Not; exact ⟨by omega, hno.2⟩)
                have : end1.val = built.plan.seq.val := congrArg UScalar.val this
                have hseq_le := hpf.seq_le_max
                rw [cp_snd, s5_max] at hgt; omega
              exact hos_t ⟨hocc, hmeq⟩
          have hka_pair : (c_pre6.incarnation.keep_alive_from = now ∧ 0 < c_pre6.incarnation.probes_unanswered.val) ∨
              (c_pre6.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ c_pre6.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
                c_pre6.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
                c_pre6.incarnation.last_keep_alive = c.incarnation.last_keep_alive) := by
            by_cases his_ka : built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
                (built.plan.flags &&& arrive.FIN) = 0#u8
            · obtain ⟨_, hkaf_now, hpr_pos⟩ := hka_t his_ka
              exact Or.inl ⟨by rw [cp_kaf, s5_kaf, hkaf_now], by rw [cp_pr, s5_pr]; exact hpr_pos⟩
            · obtain ⟨hkao_eq, hkaf_eq, hpr_eq, hlka_eq⟩ := hka_f his_ka
              exact Or.inr ⟨by rw [cp_kao, s5_kao, hkao_eq], by rw [cp_kaf, s5_kaf, hkaf_eq], by rw [cp_pr, s5_pr, hpr_eq],
                by rw [cp_lka, s5_lka, hlka_eq]⟩
          exact sent_idle_deadline_step c c_pre6 now hka_ms hut_ms hrto hidle
            (by rw [cp_snd, s5_iss]) (by rw [cp_snd, s5_una]) huna_max
            (by rw [cp_snd, s5_max, hmax1_v]; exact Nat.le_max_right _ _)
            (by rw [cp_snd, s5_win]) (cp_rtt.trans s5_rtt) hpa_eq (cp_kms.trans s5_kms)
            (cp_ums.trans s5_ums) (cp_lh.trans s5_lh) (by rw [cp_st, s5_st]; exact hs3_st)
            hos_pair hka_pair (by rwa [a17] at hreach)
        exact timerReached_mono_ge c.incarnation.timers.idle self6.incarnation.timers.idle now hle_c
      · rw [timerReached_of_not _ _ hreach]; exact Nat.zero_le _
    exact ⟨a1.trans cp_st, a11.trans cp_ao, a8.trans cp_res, a10.trans cp_kao, a7.trans cp_snd,
      a6.trans cp_isn, a4.trans hpa_eq, a5.trans cp_rst, a3.trans cp_reo, by rw [a9]; exact cp_rxt,
      a12.trans cp_tw, a14.trans cp_ack, by rw [a2]; exact cp_cm.trans s5_cm,
      by rw [a13, ← s5_ret]; exact cp_ret, hid_le⟩

theorem probeAnsBit_clear_reopen {B E : Type} (before after : conn.Conn B E)
    (wasReopened : before.reopen.from_tw = true)
    (cleared : after.reopen.from_tw = false) :
    probeAnsBit after < probeAnsBit before := by
  unfold probeAnsBit
  rw [cleared, wasReopened]
  cases after.incarnation.probe_answered <;> cases before.incarnation.probe_answered <;> decide

theorem sent_pa_drop_idle {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (idle : Bool) (c c_pre6 self6 : conn.Conn B E)
    (hpa_no : c_pre6.incarnation.probe_answered = conn.Answered.No)
    (hreo : c_pre6.reopen = c.reopen)
    (hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6) :
    self6.incarnation.probe_answered = conn.Answered.No ∧ self6.reopen = c.reopen := by
  cases idle with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op; obtain rfl := ok_inj hs6_op; exact ⟨hpa_no, hreo⟩
  | true =>
    simp only [↓reduceIte] at hs6_op
    have ha := arm_idle_spec iR iM eR eM c_pre6 self6 hs6_op
    exact ⟨ha.probe_answered.trans hpa_no, ha.reopen.trans hreo⟩

theorem sent_selected_fields {B E : Type}
    (c self1 self2 self3 self4 self5 : conn.Conn B E) (next1 max1 : U64)
    (hs1_eq : self1 =
      { c with incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive })
    (hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin } })
    (hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv,
        incarnation.send_cold := { self4.incarnation.send_cold with
          first_syn_ack := self5.incarnation.send_cold.first_syn_ack } }) :
    self5.incarnation.state = self3.incarnation.state ∧ self5.incarnation.resend = self1.incarnation.resend ∧ self5.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt ∧
    self5.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed ∧ self5.incarnation.keep_alive_from = self2.incarnation.keep_alive_from ∧
    self5.incarnation.outstanding_since = self2.incarnation.outstanding_since ∧ self5.incarnation.probes_unanswered = self2.incarnation.probes_unanswered ∧
    self5.incarnation.send.iss = c.incarnation.send.iss ∧ self5.incarnation.send.una = c.incarnation.send.una ∧ self5.incarnation.send.next = next1 ∧
    self5.incarnation.send.max = max1 ∧ self5.incarnation.send.window = c.incarnation.send.window ∧
    self5.incarnation.rtt = c.incarnation.rtt ∧ self5.incarnation.isn = c.incarnation.isn ∧ self5.incarnation.probe_answered = c.incarnation.probe_answered ∧
    self5.reset = c.reset ∧ self5.settings.keep_alive_ms = c.settings.keep_alive_ms ∧
    self5.settings.user_timeout_ms = c.settings.user_timeout_ms ∧ self5.incarnation.last_heard = c.incarnation.last_heard ∧
    self5.reopen = self3.reopen ∧ self5.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
    self5.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧ self5.incarnation.timers.idle = c.incarnation.timers.idle ∧
    (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    self5.incarnation.last_keep_alive = self2.incarnation.last_keep_alive := by
  refine ⟨by rw [hs5_eq, hs4_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq], by rw [hs5_eq, hs4_eq, hs3_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq], by rw [hs5_eq, hs4_eq, hs3_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq],
    by rw [hs5_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq]⟩

/-- An owed ACK leaves the first fast retransmission pending. -/
theorem resend_waits_first_fast {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (state : row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 ∨
      row.incarnation.state = .CloseWait ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck)
    (fast : row.incarnation.congestion.recovery = .Fast) (first : row.incarnation.resend = .First)
    (ack : plan.flags = arrive.ACK) (sequence : plan.seq = row.incarnation.send.max)
    (owed : row.incarnation.ack_owed = true) :
    output.Conn.resend_waits iR iM eR eM row plan = ok true := by
  unfold output.Conn.resend_waits
  rcases state with s | s | s | s | s | s <;>
    simp [ack, sequence, owed, s, fast, first, bind_ok]

private theorem resend_waits_ack {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (run : output.Conn.resend_waits iR iM eR eM row plan = ok true) :
    row.incarnation.ack_owed = true ∧ plan.flags = arrive.ACK := by
  unfold output.Conn.resend_waits at run
  by_cases flags : plan.flags = arrive.ACK
  · cases owed : row.incarnation.ack_owed
    · by_cases seq : plan.seq = row.incarnation.send.max <;> simp [flags, seq, owed] at run
    · exact ⟨rfl, flags⟩
  · simp [flags] at run

private theorem resent_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (plan : output.Plan)
    (pending : row.incarnation.resend ≠ .No)
    (run : output.Conn.resent iR iM eR eM row plan.seq plan.text row.incarnation.send.max = ok after) :
    after = { row with incarnation.resend := after.incarnation.resend, incarnation.congestion := after.incarnation.congestion, incarnation.send_cold := after.incarnation.send_cold } ∧
    SendResendFrame row after plan := by
  unfold output.Conn.resent at run
  split at run
  · rename_i empty
    obtain rfl := ok_inj run
    refine ⟨rfl, Or.inr ⟨fun _ => rfl, fun _ => rfl, fun _ => Or.inl rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
    by_cases t0 : plan.text = 0#u64
    · exact Or.inl t0
    · simp only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv] at empty
      rcases empty with h | h
      · exact Or.inr (Or.inl h)
      · exact absurd (by simpa using h) t0
  · rename_i notEmpty
    have text : plan.text ≠ 0#u64 := fun zero => notEmpty (by simp [zero])
    obtain ⟨endPos, advance, run⟩ := bind_ok_inv run
    have endValue := add_ok_val64 plan.seq plan.text endPos advance
    have seqLt0 : plan.seq.val < row.incarnation.send.max.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv,
        not_le] at notEmpty
      exact notEmpty.1
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    cases resend : row.incarnation.resend with
    | No => exact (pending resend).elim
    | First =>
      simp only [resend, bind_ok, ↓reduceIte] at run
      obtain rfl := ok_inj run
      refine ⟨rfl, Or.inr ⟨?_, fun _ => rfl, ?_, Or.inr ⟨endValue, seqLt0, text, ?_⟩⟩⟩
      · intro impossible; simp [resend] at impossible
      · intro impossible; simp [resend] at impossible
      · rw [resend]; intro impossible; cases impossible
    | Lost =>
      simp only [resend, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      simp only [lift, bind_ok] at run
      split at run
      · obtain rfl := ok_inj run
        refine ⟨rfl, Or.inr ⟨?_, ?_, fun _ => Or.inl rfl, Or.inr ⟨endValue, seqLt0, text, ?_⟩⟩⟩
        · intro impossible; simp [resend] at impossible
        · intro impossible; simp [resend] at impossible
        · rw [resend]; intro impossible; cases impossible
      · rename_i keepCond
        have seqLt : plan.seq.val < row.incarnation.send.max.val := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv,
            not_le] at notEmpty
          exact notEmpty.1
        have budget : row.incarnation.send_cold.ep_seg_sent.val + 1 <
            row.incarnation.send_cold.ep_seg_budget.val := by
          have hlt : (core.num.U64.saturating_add row.incarnation.send_cold.ep_seg_sent 1#u64).val <
              row.incarnation.send_cold.ep_seg_budget.val := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at keepCond
            have := keepCond.2
            simp only [ge_iff_le, UScalar.le_equiv, not_le] at this
            exact this
          have hmax : UScalar.max .U64 = 18446744073709551615 := by
            rw [UScalar.max_def]; simp [UScalarTy.numBits]
          rw [core.num.U64.saturating_add_val_eq, hmax] at hlt
          have hb : row.incarnation.send_cold.ep_seg_budget.val ≤ 18446744073709551615 := by
            scalar_tac
          change min 18446744073709551615 (row.incarnation.send_cold.ep_seg_sent.val + (1#u64).val) <
            row.incarnation.send_cold.ep_seg_budget.val at hlt
          have h1 : (1#u64).val = 1 := rfl
          rw [h1] at hlt
          omega
        obtain rfl := ok_inj run
        refine ⟨rfl, Or.inr ⟨?_, ?_, fun _ => Or.inr ⟨rfl, text, fun _ => endValue, budget, seqLt⟩,
          Or.inr ⟨endValue, seqLt, text, ?_⟩⟩⟩
        · intro impossible
          rw [resend] at impossible
          cases impossible
        · intro impossible
          rw [resend] at impossible
          cases impossible
        · rw [resend]; intro impossible; cases impossible

/-- `Conn::resent` keeps the largest flight segment and the Limited Transmit count and credit. -/
private theorem resent_cold_counts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (start text prevMax : U64)
    (h : output.Conn.resent iR iM eR eM c start text prevMax = ok c') :
    c'.incarnation.send_cold.largest_flight_segment = c.incarnation.send_cold.largest_flight_segment ∧
    c'.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
    c'.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
    c'.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd := by
  unfold output.Conn.resent at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;> (obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl⟩)

/-- The first send step keeps the largest flight segment and the Limited Transmit count and
credit. -/
theorem sent_resent_cold {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 : conn.Conn B E) (built : output.Built) (plan : output.Plan)
    (r0 : conn.Resend) (b0 : Bool) (hr0_eq : r0 = c.incarnation.resend)
    (hs1 : (if b0 = true then ok ({ c with incarnation.resend := r0 }, built.plan)
      else do
        let self2 ←
          if built.plan.text > 0#u64 then
            output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
              built.plan.seq built.plan.text c.incarnation.send.max
          else do
            let kept ← output.Conn.resend_waits iR iM eR eM { c with incarnation.resend := r0 } built.plan
            if kept then ok { c with incarnation.resend := r0 }
            else
              output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
                built.plan.seq built.plan.text c.incarnation.send.max
        ok (self2, built.plan)) = ok (self1, plan)) :
    self1.incarnation.send_cold.largest_flight_segment = c.incarnation.send_cold.largest_flight_segment ∧
    self1.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
    self1.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
    self1.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd := by
  cases b0 with
  | true =>
    simp only [↓reduceIte] at hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    exact ⟨rfl, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨self2, selected, hs1⟩ := bind_ok_inv hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    have same : { c with incarnation.resend := r0 } = c := by rw [hr0_eq]
    rw [same] at selected
    split at selected
    · exact resent_cold_counts iR iM eR eM _ _ _ _ _ selected
    · obtain ⟨kept, _, result⟩ := bind_ok_inv selected
      cases kept
      · exact resent_cold_counts iR iM eR eM _ _ _ _ _ result
      · obtain rfl := ok_inj result
        exact ⟨rfl, rfl, rfl, rfl⟩

/-- The recovery bookkeeping `Conn::resent` leaves alone: the previous loss window, the
episode's flight, budget, count, last send and round ends, and the congestion state. -/
def ResentCongKeep {B E : Type} (c c' : conn.Conn B E) : Prop :=
  c'.incarnation.send_cold.prev_loss_start = c.incarnation.send_cold.prev_loss_start ∧
  c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
  c'.incarnation.send_cold.loss_flight = c.incarnation.send_cold.loss_flight ∧
  c'.incarnation.send_cold.ep_seg_budget = c.incarnation.send_cold.ep_seg_budget ∧
  c'.incarnation.send_cold.ep_seg_sent = c.incarnation.send_cold.ep_seg_sent ∧
  c'.incarnation.send_cold.ep_last_seq = c.incarnation.send_cold.ep_last_seq ∧
  (c'.incarnation.send_cold.ep_min_until, c'.incarnation.send_cold.ep_round_until) =
    (c.incarnation.send_cold.ep_min_until, c.incarnation.send_cold.ep_round_until) ∧
  c'.incarnation.congestion = c.incarnation.congestion ∧
  c'.incarnation.send_cold.ep_partial = c.incarnation.send_cold.ep_partial

private theorem resent_cong_keep {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (start text prevMax : U64)
    (h : output.Conn.resent iR iM eR eM c start text prevMax = ok c') :
    ResentCongKeep c c' := by
  unfold output.Conn.resent at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, _⟩, hr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hrep : { c.incarnation.congestion with repair := r } = c.incarnation.congestion := by
      cases hc : c.incarnation.congestion.repair <;> rw [hc] at hr <;>
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hr) <;> rw [← hc]
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrep, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;> (obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrep, rfl⟩)

/-- The first send step keeps the recovery bookkeeping (`ResentCongKeep`). -/
theorem sent_resent_cong {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 : conn.Conn B E) (built : output.Built) (plan : output.Plan)
    (r0 : conn.Resend) (b0 : Bool) (hr0_eq : r0 = c.incarnation.resend)
    (hs1 : (if b0 = true then ok ({ c with incarnation.resend := r0 }, built.plan)
      else do
        let self2 ←
          if built.plan.text > 0#u64 then
            output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
              built.plan.seq built.plan.text c.incarnation.send.max
          else do
            let kept ← output.Conn.resend_waits iR iM eR eM { c with incarnation.resend := r0 } built.plan
            if kept then ok { c with incarnation.resend := r0 }
            else
              output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
                built.plan.seq built.plan.text c.incarnation.send.max
        ok (self2, built.plan)) = ok (self1, plan)) :
    ResentCongKeep c self1 := by
  cases b0 with
  | true =>
    simp only [↓reduceIte] at hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨self2, selected, hs1⟩ := bind_ok_inv hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    have same : { c with incarnation.resend := r0 } = c := by rw [hr0_eq]
    rw [same] at selected
    split at selected
    · exact resent_cong_keep iR iM eR eM _ _ _ _ _ selected
    · obtain ⟨kept, _, result⟩ := bind_ok_inv selected
      cases kept
      · exact resent_cong_keep iR iM eR eM _ _ _ _ _ result
      · obtain rfl := ok_inj result
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The first send step either holds a resend for an owed ACK or updates the resend cursor:
HighRxt moves, to the end of the text, exactly when a resend with text went below SND.MAX. -/
theorem sent_resent_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 : conn.Conn B E) (built : output.Built) (plan : output.Plan)
    (r0 : conn.Resend) (b0 : Bool) (hr0_eq : r0 = c.incarnation.resend)
    (hb0_iff : b0 = true ↔ c.incarnation.resend = conn.Resend.No)
    (hs1 : (if b0 = true then ok ({ c with incarnation.resend := r0 }, built.plan)
      else do
        let self2 ←
          if built.plan.text > 0#u64 then
            output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
              built.plan.seq built.plan.text c.incarnation.send.max
          else do
            let kept ← output.Conn.resend_waits iR iM eR eM { c with incarnation.resend := r0 } built.plan
            if kept then ok { c with incarnation.resend := r0 }
            else
              output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
                built.plan.seq built.plan.text c.incarnation.send.max
        ok (self2, built.plan)) = ok (self1, plan)) :
    plan = built.plan ∧
    self1 = { c with incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold } ∧
    ((c.incarnation.resend = .No → self1.incarnation.resend = .No) ∧
      (built.plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c built.plan = ok true →
        c.incarnation.resend = .First → self1.incarnation.resend = .First)) ∧
    SendResendFrame c self1 built.plan ∧
    (self1.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      self1.incarnation.send_cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
      self1.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end) := by
  cases b0 with
  | true =>
    have no := hb0_iff.1 rfl
    simp only [↓reduceIte] at hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    refine ⟨rfl, by rw [hr0_eq], ⟨fun _ => hr0_eq.trans no, ?_⟩,
      Or.inr ⟨?_, ?_, ?_, Or.inl ⟨rfl, Or.inr (Or.inr no)⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro _ _ first
      rw [no] at first
      cases first
    · exact fun _ => hr0_eq.trans no
    · intro first
      rw [no] at first
      cases first
    · intro lost
      rw [no] at lost
      cases lost
  | false =>
    have pending : c.incarnation.resend ≠ .No := fun no => absurd (hb0_iff.2 no) (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨self2, selected, hs1⟩ := bind_ok_inv hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    have same : { c with incarnation.resend := r0 } = c := by rw [hr0_eq]
    rw [same] at selected
    have firstKept (text : built.plan.text = 0#u64)
        (waits : output.Conn.resend_waits iR iM eR eM c built.plan = ok true)
        (first : c.incarnation.resend = .First) : self2.incarnation.resend = .First := by
      have keep := selected
      simp [text, waits, bind_ok] at keep
      rw [← keep]
      exact first
    have branch :
        (self2 = c ∧ c.incarnation.ack_owed = true ∧ built.plan.flags = arrive.ACK ∧
          built.plan.text = 0#u64) ∨
        output.Conn.resent iR iM eR eM c built.plan.seq built.plan.text c.incarnation.send.max = ok self2 := by
      split at selected
      · exact Or.inr selected
      · rename_i notText
        obtain ⟨kept, guard, result⟩ := bind_ok_inv selected
        cases kept
        · exact Or.inr result
        · obtain rfl := ok_inj result
          have t0 : built.plan.text = 0#u64 := by
            by_contra hne
            apply notText
            have : built.plan.text.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq h)
            scalar_tac
          exact Or.inl ⟨rfl, (resend_waits_ack iR iM eR eM c built.plan guard).1,
            (resend_waits_ack iR iM eR eM c built.plan guard).2, t0⟩
    rcases branch with ⟨rfl, owed, ack, t0⟩ | resent
    · exact ⟨rfl, rfl, ⟨id, firstKept⟩, Or.inl ⟨rfl, rfl, owed, ack, t0⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨shape, frame⟩ := resent_frame iR iM eR eM c self2 built.plan pending resent
      exact ⟨rfl, shape, ⟨fun no => (pending no).elim, firstKept⟩, frame,
        resent_cursor_fields iR iM eR eM _ _ _ _ _ resent⟩

open Classical in
/-- Step 2 of `output.Conn.sent`: `Conn::idle_sent` when the idle timers run. -/
theorem sent_idle_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 self2 : conn.Conn B E) (built : output.Built) (now : U64) (idle : Bool)
    (hs1_eq : self1 = { c with
      incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (hidle_iff : idle = true ↔ c.incarnation.idle = conn.Idle.On)
    (hs2 : (if idle = true then alive.Conn.idle_sent iR iM eR eM self1 built.plan now
      else ok self1) = ok self2) :
    self2 = { self1 with
      incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
      incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive } ∧
    (self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
     (c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ self2.incarnation.keep_alive_owed = conn.KeepAlive.No)) ∧
    (c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self2.incarnation.last_keep_alive = c.incarnation.last_keep_alive)) ∧
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) → self2.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since)) ∧
    self2.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8) then now
      else c.incarnation.last_keep_alive := by
  set syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  cases idle with
  | false =>
    have hoff : c.incarnation.idle ≠ .On := fun hon => by have := hidle_iff.2 hon; cases this
    simp only [Bool.false_eq_true, ↓reduceIte] at hs2
    obtain rfl := ok_inj hs2
    exact ⟨rfl, Or.inl (by rw [hs1_eq]), fun hon => absurd hon hoff,
      by rw [ite_eq_right (fun h => hoff h.1), hs1_eq]⟩
  | true =>
    have hon : c.incarnation.idle = .On := hidle_iff.1 rfl
    simp only [↓reduceIte, TcpLayerTopTimersEmitSent.idle_sent_spec] at hs2
    obtain rfl := ok_inj hs2
    have hpr_pos : 0 < (core.num.U8.saturating_add self1.incarnation.probes_unanswered 1#u8).val := by
      rw [core.num.U8.saturating_add_val_eq]
      simp only [U8.max, UScalar.max, UScalar.cMax, U8.numBits, UScalarTy.numBits]
      have h1 : (1#u8 : U8).val = 1 := rfl
      omega
    refine ⟨rfl, ?_, fun _ => ⟨⟨fun hc => ?_, fun hnc => ?_⟩, fun hc => ?_, fun hnc => ?_⟩, ?_⟩
    · dsimp only
      split
      · cases h1 : c.incarnation.keep_alive_owed
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (by rw [hs1_eq])
    · have hsn : self1.incarnation.send.next = c.incarnation.send.next := by rw [hs1_eq]
      dsimp only; rw [hsn]; simp [hc, hpr_pos]
    · have hsn : self1.incarnation.send.next = c.incarnation.send.next := by rw [hs1_eq]
      have hka1 : self1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed := by rw [hs1_eq]
      have hkf1 : self1.incarnation.keep_alive_from = c.incarnation.keep_alive_from := by rw [hs1_eq]
      have hpu1 : self1.incarnation.probes_unanswered = c.incarnation.probes_unanswered := by rw [hs1_eq]
      have hlk1 : self1.incarnation.last_keep_alive = c.incarnation.last_keep_alive := by rw [hs1_eq]
      dsimp only; rw [hsn]; simp [hnc, hka1, hkf1, hpu1, hlk1]
    · have hsm : self1.incarnation.send.max = c.incarnation.send.max := by rw [hs1_eq]
      have hsu : self1.incarnation.send.una = c.incarnation.send.una := by rw [hs1_eq]
      have ht : (decide (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
          decide (c.incarnation.send.max = c.incarnation.send.una)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc.1, hc.2⟩
      dsimp only; rw [hsm, hsu, ht]; rfl
    · have hsm : self1.incarnation.send.max = c.incarnation.send.max := by rw [hs1_eq]
      have hsu : self1.incarnation.send.una = c.incarnation.send.una := by rw [hs1_eq]
      have hos1 : self1.incarnation.outstanding_since = c.incarnation.outstanding_since := by rw [hs1_eq]
      dsimp only; rw [hsm, hsu]
      have hf : (decide (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
          decide (c.incarnation.send.max = c.incarnation.send.una)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases h1 : 0 < built.plan.text.val ∨ syn_fin ≠ 0#u8
        · right; intro h2; exact hnc ⟨h1, h2⟩
        · left; exact h1
      rw [hf]; exact hos1
    · have hsn : self1.incarnation.send.next = c.incarnation.send.next := by rw [hs1_eq]
      have hlk1 : self1.incarnation.last_keep_alive = c.incarnation.last_keep_alive := by rw [hs1_eq]
      dsimp only
      rw [hsn, hlk1]
      by_cases hk : built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
          (built.plan.flags &&& arrive.FIN) = 0#u8
      · simp [hk, hon]
      · simp [hk]

/-- Step 3 of `output.Conn.sent`: the end of the sequence space the segment uses, and
`Conn::after_fin_sent` for a FIN. -/
theorem sent_end_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 self2 self3 : conn.Conn B E) (built : output.Built) (end1 : U64)
    (hs1_eq : self1 = { c with
      incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive })
    (hs3 : (if (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 then do
          let end1 ← built.plan.seq + built.plan.text
          ok (self2, end1)
        else do
          let self4 ←
            if (core.convert.num.FromU64Bool.from (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) != 0#u64) = true
            then do
              let i3 ← built.plan.seq + built.plan.text
              output.Conn.after_fin_sent iR iM eR eM
                { self2 with incarnation.send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } }
            else ok self2
          let i3 ← built.plan.seq + built.plan.text
          let i4 ← i3 + core.convert.num.FromU64Bool.from (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
          let end1 ← i4 + core.convert.num.FromU64Bool.from (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
          ok (self4, end1)) = ok (self3, end1)) :
    self3 = { self2 with incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin } } ∧
      (self3.incarnation.state = c.incarnation.state ∨
       (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
       (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
       (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck)) ∧
      (self3.reopen = c.reopen ∨
        (c.reopen.from_tw = true ∧ self3.reopen.from_tw = false)) ∧
      end1.val = built.plan.seq.val + built.plan.text.val +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0) ∧
      (end1 ≠ built.plan.seq ↔ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) ∧
      (self3.incarnation.state = .Established → c.incarnation.state = .Established ∧ self3.incarnation.send.fin = c.incarnation.send.fin) ∧
      ((((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
        c.incarnation.state = .SynReceived → self3.incarnation.state = .FinWait1) := by
  set syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  by_cases hsf0 : syn_fin = 0#u8
  · simp only [hsf0, ↓reduceIte] at hs3
    obtain ⟨e1, he1, hs3⟩ := bind_ok_inv hs3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs3)
    have he1v := add_ok_val64 built.plan.seq built.plan.text e1 he1
    have hsyn0 : (((0#u8 : U8) &&& arrive.SYN) != 0#u8) = false := by unfold arrive.SYN; decide
    have hfin0 : (((0#u8 : U8) &&& arrive.FIN) != 0#u8) = false := by unfold arrive.FIN; decide
    refine ⟨by cases self2; rfl, Or.inl (by rw [hs2_eq, hs1_eq]),
      Or.inl (by rw [hs2_eq, hs1_eq]), by rw [hsf0, hsyn0, hfin0]; simp [he1v], ?_, ?_,
      fun hf _ => by rw [hsf0, hfin0] at hf; cases hf⟩
    · constructor
      · intro hne; left; by_contra h0
        apply hne; apply UScalar.eq_of_val_eq; omega
      · rintro (hpos | hne)
        · intro heq; have := congrArg UScalar.val heq; omega
        · exact absurd hsf0 hne
    · intro established
      rw [hs2_eq, hs1_eq] at established ⊢
      exact ⟨established, rfl⟩
  · simp only [hsf0, ↓reduceIte, lift, bind_ok] at hs3
    obtain ⟨self4, hs4, hs3⟩ := bind_ok_inv hs3
    obtain ⟨i3, hi3, hs3⟩ := bind_ok_inv hs3
    obtain ⟨i4, hi4, hs3⟩ := bind_ok_inv hs3
    obtain ⟨e1, he1, hs3⟩ := bind_ok_inv hs3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs3)
    have hi3v := add_ok_val64 built.plan.seq built.plan.text i3 hi3
    have hi4v := add_ok_val64 i3 _ i4 hi4
    have he1v := add_ok_val64 i4 _ e1 he1
    rw [from_u64_bool_val] at hi4v he1v
    have hsf_pos : (if (syn_fin &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if (syn_fin &&& arrive.FIN) != 0#u8 then 1 else 0) ≥ 1 := by
      rcases syn_fin_nonzero_has_bit built.plan.flags hsf0 with hs | hf
      · simp [syn_fin, hs]
      · simp [syn_fin, hf]
    have hs4_f : self4 = { self2 with incarnation.state := self4.incarnation.state, reopen := self4.reopen, incarnation.send := { self2.incarnation.send with fin := self4.incarnation.send.fin } } ∧
        (self4.incarnation.state = c.incarnation.state ∨
         (c.incarnation.state = .SynReceived ∧ self4.incarnation.state = .FinWait1) ∨
         (c.incarnation.state = .Established ∧ self4.incarnation.state = .FinWait1) ∨
         (c.incarnation.state = .CloseWait ∧ self4.incarnation.state = .LastAck)) ∧
        (self4.reopen = c.reopen ∨
          (c.reopen.from_tw = true ∧ self4.reopen.from_tw = false)) ∧
        (self4.incarnation.state = .Established → c.incarnation.state = .Established ∧ self4.incarnation.send.fin = c.incarnation.send.fin) ∧
        (((syn_fin &&& arrive.FIN) != 0#u8) = true →
          c.incarnation.state = .SynReceived → self4.incarnation.state = .FinWait1) := by
      split at hs4
      next =>
        obtain ⟨i3', _, hs4⟩ := bind_ok_inv hs4
        obtain ⟨ha1, ha2, hReopen⟩ := after_fin_sent_fields iR iM eR eM _ self4 hs4
        rw [hs2_eq, hs1_eq] at ha2
        rw [show self2.reopen = c.reopen by rw [hs2_eq, hs1_eq]] at hReopen
        refine ⟨by rw [ha1], ha2, hReopen, ?_, fun _ synRecv => ?_⟩
        rotate_left
        · have finSent := TcpLayerTopTimersEmitSent.after_fin_sent_spec iR iM eR eM
            { self2 with incarnation.send.fin := .Sent i3' }
          have shape := ok_inj (hs4.symm.trans finSent)
          rw [shape]
          change (match self2.incarnation.state with
            | .SynReceived | .Established => conn.State.FinWait1
            | .CloseWait => conn.State.LastAck
            | state => state) = .FinWait1
          rw [show self2.incarnation.state = c.incarnation.state by rw [hs2_eq, hs1_eq], synRecv]
        intro established
        have finSent := TcpLayerTopTimersEmitSent.after_fin_sent_spec iR iM eR eM
          { self2 with incarnation.send.fin := .Sent i3' }
        have shape := ok_inj (hs4.symm.trans finSent)
        rw [shape] at established
        change (match self2.incarnation.state with
          | .SynReceived | .Established => conn.State.FinWait1
          | .CloseWait => conn.State.LastAck
          | state => state) = .Established at established
        cases state : self2.incarnation.state <;> simp [state] at established
      next noFin =>
        obtain rfl := ok_inj hs4
        refine ⟨by cases self2; rfl, Or.inl (by rw [hs2_eq, hs1_eq]),
          Or.inl (by rw [hs2_eq, hs1_eq]), ?_, fun finBit _ => ?_⟩
        · intro established
          rw [hs2_eq, hs1_eq] at established ⊢
          exact ⟨established, rfl⟩
        · exfalso
          apply noFin
          rw [finBit]
          apply bne_iff_ne.mpr
          intro zero
          have one := from_u64_bool_val true
          rw [zero] at one
          simp at one
    refine ⟨hs4_f.1, hs4_f.2.1, hs4_f.2.2.1, by omega, ?_, hs4_f.2.2.2.1, hs4_f.2.2.2.2⟩
    constructor
    · intro _; exact Or.inr hsf0
    · intro _ heq; have := congrArg UScalar.val heq; omega

end TcpLayerTopTimersBurstSent
