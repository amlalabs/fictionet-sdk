import FictionetLayerTcp.Groups.arrive_Conn_recovery_acked
import Library

/-! # `Conn::recovery_acked`, the one place proofs read it

`arrive.Conn.recovery_acked self` decides what retransmission is owed after an
ACK of new data arrives:

- Outside `Fast` recovery (`not_fast`): clears `resend` to `Resend.No`.
- In `Fast` recovery with `Repair.Sack` (`sack`): delegates to
  `arrive.Conn.sack_recovery`.
- In `Fast` recovery with `Repair.Partial` and `SND.UNA ≥ rxt` (`partial_resend`):
  marks `ep_partial` as `PartialAck.Seen` and sets `resend` to `Resend.First`.
- In `Fast` recovery with `Repair.Partial` and `SND.UNA < rxt`
  (`partial_no_resend`): marks `ep_partial` as `PartialAck.Seen` and sets
  `resend` to `Resend.No`.

`recovery_acked_effect` states a run as `RecoveryAckedRun`. This is the only
file that unfolds `arrive.Conn.recovery_acked`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.recovery_acked` produces. -/
inductive RecoveryAckedRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- Outside fast recovery: no retransmission is owed. -/
  | not_fast
      (not_fast : self.incarnation.congestion.recovery ≠ congestion.Recovery.Fast) :
      RecoveryAckedRun self
        { self with
          incarnation :=
            { self.incarnation with
              resend := conn.Resend.No } }
  /-- In fast recovery with SACK repair: delegates to `sack_recovery`. -/
  | sack {out : conn.Conn B E}
      (fast : self.incarnation.congestion.recovery = congestion.Recovery.Fast)
      (repair : self.incarnation.congestion.repair = congestion.Repair.Sack)
      (sack_ok : arrive.Conn.sack_recovery iR iM eR eM self = ok out) :
      RecoveryAckedRun self out
  /-- In fast recovery with partial repair and `SND.UNA ≥ rxt`: marks partial
  ACK seen and requests `Resend.First`. -/
  | partial_resend
      (fast : self.incarnation.congestion.recovery = congestion.Recovery.Fast)
      (repair : self.incarnation.congestion.repair = congestion.Repair.Partial)
      (past_rxt : self.incarnation.send_cold.rxt ≤ self.incarnation.send.una) :
      RecoveryAckedRun self
        { self with
          incarnation :=
            { self.incarnation with
              resend := conn.Resend.First,
              send_cold :=
                { self.incarnation.send_cold with
                  ep_partial := conn.PartialAck.Seen } } }
  /-- In fast recovery with partial repair and `SND.UNA < rxt`: marks partial
  ACK seen and sets `resend` to `Resend.No`. -/
  | partial_no_resend
      (fast : self.incarnation.congestion.recovery = congestion.Recovery.Fast)
      (repair : self.incarnation.congestion.repair = congestion.Repair.Partial)
      (before_rxt : self.incarnation.send.una < self.incarnation.send_cold.rxt) :
      RecoveryAckedRun self
        { self with
          incarnation :=
            { self.incarnation with
              resend := conn.Resend.No,
              send_cold :=
                { self.incarnation.send_cold with
                  ep_partial := conn.PartialAck.Seen } } }

theorem recovery_acked_to_run {self out : conn.Conn B E}
    (h : arrive.Conn.recovery_acked iR iM eR eM self = ok out) :
    RecoveryAckedRun iR iM eR eM self out := by
  unfold arrive.Conn.recovery_acked at h
  cases hrec : self.incarnation.congestion.recovery with
  | None =>
    have hcong : { self.incarnation.congestion with recovery := congestion.Recovery.None } =
        self.incarnation.congestion := by
      rw [← hrec]
    simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hcong] at h
    cases Library.ok_inj h
    exact .not_fast (by simp [hrec])
  | Timeout =>
    have hcong : { self.incarnation.congestion with recovery := congestion.Recovery.Timeout } =
        self.incarnation.congestion := by
      rw [← hrec]
    simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hcong] at h
    cases Library.ok_inj h
    exact .not_fast (by simp [hrec])
  | Fast =>
    simp only [hrec, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    cases hrep : self.incarnation.congestion.repair with
    | Sack =>
      have hself :
          { self with
            incarnation :=
              { self.incarnation with
                congestion :=
                  { self.incarnation.congestion with
                    recovery := congestion.Recovery.Fast,
                    repair := congestion.Repair.Sack } } } = self := by
        rw [← hrec, ← hrep]
      simp only [hrep, bind_ok, uncurry_apply_pair, ↓reduceIte, hself] at h
      exact .sack hrec hrep h
    | Partial =>
      have hcong :
          { self.incarnation.congestion with
            recovery := congestion.Recovery.Fast,
            repair := congestion.Repair.Partial } = self.incarnation.congestion := by
        rw [← hrec, ← hrep]
      simp only [hrep, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hcong] at h
      by_cases hrxt : self.incarnation.send.una >= self.incarnation.send_cold.rxt
      · simp only [hrxt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .partial_resend hrec hrep hrxt
      · simp only [hrxt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .partial_no_resend hrec hrep (Nat.lt_of_not_le hrxt)

theorem recovery_acked_of_run {self out : conn.Conn B E}
    (run : RecoveryAckedRun iR iM eR eM self out) :
    arrive.Conn.recovery_acked iR iM eR eM self = ok out := by
  unfold arrive.Conn.recovery_acked
  cases run with
  | not_fast not_fast =>
    cases hrec : self.incarnation.congestion.recovery with
    | Fast => exact absurd hrec not_fast
    | None =>
      have hcong : { self.incarnation.congestion with recovery := congestion.Recovery.None } =
          self.incarnation.congestion := by
        rw [← hrec]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hcong]
    | Timeout =>
      have hcong : { self.incarnation.congestion with recovery := congestion.Recovery.Timeout } =
          self.incarnation.congestion := by
        rw [← hrec]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hcong]
  | sack fast repair sack_ok =>
    have hself :
        { self with
          incarnation :=
            { self.incarnation with
              congestion :=
                { self.incarnation.congestion with
                  recovery := congestion.Recovery.Fast,
                  repair := congestion.Repair.Sack } } } = self := by
      rw [← fast, ← repair]
    simp only [fast, repair, bind_ok, uncurry_apply_pair, ↓reduceIte, hself]
    exact sack_ok
  | partial_resend fast repair past_rxt =>
    have hcong :
        { self.incarnation.congestion with
          recovery := congestion.Recovery.Fast,
          repair := congestion.Repair.Partial } = self.incarnation.congestion := by
      rw [← fast, ← repair]
    have hge : self.incarnation.send.una >= self.incarnation.send_cold.rxt := past_rxt
    simp only [fast, repair, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      hcong, hge]
  | partial_no_resend fast repair before_rxt =>
    have hcong :
        { self.incarnation.congestion with
          recovery := congestion.Recovery.Fast,
          repair := congestion.Repair.Partial } = self.incarnation.congestion := by
      rw [← fast, ← repair]
    have hnot : ¬ self.incarnation.send.una >= self.incarnation.send_cold.rxt :=
      Nat.not_le_of_gt before_rxt
    simp only [fast, repair, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      hcong, hnot]

/-- `arrive.Conn.recovery_acked` succeeds with `out` iff `RecoveryAckedRun` holds. -/
theorem recovery_acked_effect (self out : conn.Conn B E) :
    arrive.Conn.recovery_acked iR iM eR eM self = ok out ↔
      RecoveryAckedRun iR iM eR eM self out :=
  ⟨recovery_acked_to_run iR iM eR eM, recovery_acked_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.recovery_acked` produces the same connection. -/
theorem RecoveryAckedRun.det {self r1 r2 : conn.Conn B E}
    (h1 : RecoveryAckedRun iR iM eR eM self r1)
    (h2 : RecoveryAckedRun iR iM eR eM self r2) : r1 = r2 :=
  Library.ok_inj ((recovery_acked_of_run iR iM eR eM h1).symm.trans
    (recovery_acked_of_run iR iM eR eM h2))

/-- Outside fast recovery, `arrive.Conn.recovery_acked` clears `resend` to `Resend.No`. -/
theorem recovery_acked_not_fast_eq {self : conn.Conn B E}
    (not_fast : self.incarnation.congestion.recovery ≠ congestion.Recovery.Fast) :
    arrive.Conn.recovery_acked iR iM eR eM self =
      ok { self with incarnation := { self.incarnation with resend := conn.Resend.No } } :=
  recovery_acked_of_run iR iM eR eM (.not_fast not_fast)

/-- In fast recovery with SACK repair, `arrive.Conn.recovery_acked` reduces to `sack_recovery`. -/
theorem recovery_acked_sack_eq {self : conn.Conn B E}
    (fast : self.incarnation.congestion.recovery = congestion.Recovery.Fast)
    (repair : self.incarnation.congestion.repair = congestion.Repair.Sack) :
    arrive.Conn.recovery_acked iR iM eR eM self =
      arrive.Conn.sack_recovery iR iM eR eM self := by
  have hself :
      { self with
        incarnation :=
          { self.incarnation with
            congestion :=
              { self.incarnation.congestion with
                recovery := congestion.Recovery.Fast,
                repair := congestion.Repair.Sack } } } = self := by
    rw [← fast, ← repair]
  unfold arrive.Conn.recovery_acked
  simp only [fast, repair, bind_ok, uncurry_apply_pair, ↓reduceIte, hself]

end TcpEffect
