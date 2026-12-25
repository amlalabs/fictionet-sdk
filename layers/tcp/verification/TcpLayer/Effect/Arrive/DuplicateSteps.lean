import TcpLayer.Effect.Arrive.Duplicate
import TcpLayer.Effect.Arrive.EpRoundCheck
import TcpLayer.Effect.Arrive.InitRecoveryBudget
import TcpLayer.Effect.Arrive.CapSuccessiveLoss
import TcpLayer.Effect.Arrive.SackRecovery
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.EndLimitedCredit
import TcpLayer.Effect.Conn.RefreshColdMask

/-! # What `Conn::duplicate` writes

Each step of `DuplicateRun` names the fields it writes; `duplicate_writes` puts
them together for the whole call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (ok_inj)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The round check writes `ep_seg_sent` only, to zero, and only in fast recovery. -/
theorem DuplicateEpCheck.writes {self self1 : conn.Conn B E}
    (step : DuplicateEpCheck iR iM eR eM self self1) :
    ∃ sent : U64, self1 = { self with incarnation.send_cold.ep_seg_sent := sent } ∧
      (sent = self.incarnation.send_cold.ep_seg_sent ∨
        sent = 0#u64 ∧ self.incarnation.congestion.recovery = .Fast) := by
  cases step with
  | not_fast => exact ⟨_, rfl, .inl rfl⟩
  | fast fast checked =>
    rw [ep_round_check_eq] at checked
    cases ok_inj checked
    unfold epRoundCheck
    split
    · exact ⟨_, rfl, .inr ⟨rfl, fast⟩⟩
    · exact ⟨_, rfl, .inl rfl⟩

/-- Clearing Limited Transmit writes the cold mask and the two counters behind its mark. -/
theorem clear_limited_transmit_writes {row next : conn.Conn B E}
    (run : conn.Conn.clear_limited_transmit iR iM eR eM row = ok next) :
    ∃ (mask : U8) (limited : U64) (credit : U8), next = { row with
      incarnation.cold_mask := mask
      incarnation.send_cold := { row.incarnation.send_cold with
        limited_sent := limited, limited_credit := credit } } := by
  rw [conn.Conn.clear_limited_transmit_eq] at run
  cases ok_inj run
  exact ⟨_, _, _, rfl⟩

/-- The Limited Transmit step stores the congestion state it is given and writes the credit
and its mark. -/
theorem DuplicateLimited.writes {self1 self2 : conn.Conn B E} {eceBlock newSack : Bool}
    {c : congestion.Congestion} {cc : conn.Cc}
    (step : DuplicateLimited iR iM eR eM self1 eceBlock newSack c cc self2) :
    ∃ (mask credit : U8), self2 = { self1 with
      incarnation.congestion := c, incarnation.cc := cc
      incarnation.cold_mask := mask, incarnation.send_cold.limited_credit := credit } := by
  cases step with
  | end_credit _ ended =>
    rw [conn.Conn.end_limited_credit_eq] at ended
    cases ok_inj ended
    exact ⟨_, _, rfl⟩
  | grant => exact ⟨_, _, rfl⟩
  | no_grant => exact ⟨_, _, rfl⟩

/-- The hold of an ECN-Echo stays. -/
theorem duplicateEcnState_hold (row : conn.Conn B E) :
    (duplicateEcnState row).timer_hold = row.incarnation.ecn.timer_hold := by
  unfold duplicateEcnState
  split <;> rfl

/-- A fast retransmit owes the first segment, stops the RTT sample, owes CWR when ECN is
agreed, starts the loss episode at `flight` and writes `rxt`; any other answer writes nothing. -/
theorem DuplicateResend.changes {self1 self2 self3 : conn.Conn B E} {flight : U64}
    {eceBlock : Bool} {resend : conn.Resend}
    (step : DuplicateResend iR iM eR eM self1 self2 flight eceBlock resend self3) :
    (resend ≠ .First ∧ self3 = self2) ∨
    (resend = .First ∧ ∃ (cwnd ssthresh limited budget sent : U64) (credit mask : U8)
        (part : conn.PartialAck),
      self3 = { self2 with
        incarnation.congestion := { self2.incarnation.congestion with
          cwnd := cwnd, ssthresh := ssthresh }
        incarnation.resend := .First
        incarnation.karn := { self2.incarnation.karn with active := false }
        incarnation.ecn := duplicateEcnState self2
        incarnation.send_cold := { self2.incarnation.send_cold with
          loss_flight := flight, sack_resent := 0#u64, sack_dups := 0#u8
          limited_sent := limited, limited_credit := credit
          ep_seg_budget := budget, ep_seg_sent := sent, ep_partial := part
          rxt := self1.incarnation.send.una }
        incarnation.cold_mask := mask }) := by
  cases step with
  | keep other => exact .inl ⟨other, rfl⟩
  | first is_first cleared entry ece refresh =>
    refine .inr ⟨is_first, ?_⟩
    obtain ⟨_, _, _, rfl⟩ := clear_limited_transmit_writes cleared
    have entered : ∀ {mask : U8} {limited : U64} {credit : U8} {self6 : conn.Conn B E},
        DuplicateRecoveryEntry iR iM eR eM self1 { self2 with
          incarnation.cold_mask := mask
          incarnation.send_cold := { self2.incarnation.send_cold with
            limited_sent := limited, limited_credit := credit } } flight self6 →
        ∃ (cwnd ssthresh limited budget sent : U64) (credit mask : U8) (part : conn.PartialAck),
          self6 = { self2 with
            incarnation.congestion := { self2.incarnation.congestion with
              cwnd := cwnd, ssthresh := ssthresh }
            incarnation.send_cold := { self2.incarnation.send_cold with
              loss_flight := flight, sack_resent := 0#u64, sack_dups := 0#u8
              limited_sent := limited, limited_credit := credit
              ep_seg_budget := budget, ep_seg_sent := sent, ep_partial := part }
            incarnation.cold_mask := mask } := by
      intro _ _ _ self6 entry
      cases entry with
      | fast => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      | enter _ budget cap =>
        rw [init_recovery_budget_eq] at budget
        cases ok_inj budget
        obtain ⟨_, _, rfl⟩ := cap_successive_loss_writes iR iM eR eM cap
        exact ⟨_, _, _, _, _, _, _, _, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := entered entry
    obtain ⟨_, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
      (duplicatePreRefresh self1 _)
    cases ok_inj (refresh.symm.trans refreshed)
    cases ece <;> exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- The SACK step at the end writes what is owed, cwnd, the room and `sack_resent`: cwnd never
grows and the first segment is owed exactly when it was. -/
theorem DuplicateSackTail.writes {recovery : congestion.Recovery} {row out : conn.Conn B E}
    (step : DuplicateSackTail iR iM eR eM recovery row out) :
    ∃ (resend : conn.Resend) (cwnd room resent : U64),
      out = { row with
        incarnation.resend := resend
        incarnation.congestion := { row.incarnation.congestion with cwnd := cwnd }
        incarnation.send_cold := { row.incarnation.send_cold with
          room := room, sack_resent := resent } } ∧
      cwnd.val ≤ row.incarnation.congestion.cwnd.val ∧
      (resend = .First ↔ row.incarnation.resend = .First) ∧
      (resend = row.incarnation.resend ∨ recovery = .Fast) := by
  cases step with
  | keep => exact ⟨_, _, _, _, rfl, Nat.le_refl _, Iff.rfl, .inl rfl⟩
  | sack fast _ run =>
    obtain ⟨_, _, _, rfl, le, first, -⟩ := sack_recovery_writes iR iM eR eM run
    exact ⟨_, _, _, _, rfl, le, first, .inr fast⟩

variable (iR iM eR eM)

/-- `duplicate` writes the congestion state, what is owed, the RTT sample, the ECN answer, the
loss episode in `send_cold` and the cold mask, and nothing else. A first segment owed stays owed, HighRxt stays or
goes to SND.UNA, and the hold of an ECN-Echo stays. -/
theorem duplicate_writes {self out : conn.Conn B E} {window : U16} {eceBlock newSack : Bool}
    (h : arrive.Conn.duplicate iR iM eR eM self window eceBlock newSack = ok out) :
    ∃ congestion cc resend active ecn flight resent dups rxt limited credit budget sent part
        room mask, (self.incarnation.resend = .First → resend = .First) ∧
      (rxt = self.incarnation.send_cold.rxt ∨ rxt = self.incarnation.send.una) ∧
      ecn.timer_hold = self.incarnation.ecn.timer_hold ∧
      out = { self with
        incarnation.congestion := congestion, incarnation.cc := cc
        incarnation.resend := resend
        incarnation.karn := { self.incarnation.karn with active := active }
        incarnation.ecn := ecn
        incarnation.send_cold := { self.incarnation.send_cold with
          loss_flight := flight, sack_resent := resent, sack_dups := dups, rxt := rxt
          limited_sent := limited, limited_credit := credit
          ep_seg_budget := budget, ep_seg_sent := sent, ep_partial := part, room := room }
        incarnation.cold_mask := mask } := by
  cases duplicate_to_run iR iM eR eM h with
  | window_update ep _ tail =>
    obtain ⟨_, rfl, -⟩ := ep.writes
    obtain ⟨_, _, _, _, rfl, -, first, -⟩ := tail.writes
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, first.mpr, .inl rfl, rfl, rfl⟩
  | duplicate ep _ _ _ _ _ limited resend tail =>
    obtain ⟨_, rfl, -⟩ := ep.writes
    obtain ⟨_, _, rfl⟩ := limited.writes
    obtain ⟨_, _, _, _, rfl, -, first, -⟩ := tail.writes
    obtain ⟨-, rfl⟩ | ⟨-, _, _, _, _, _, _, _, _, rfl⟩ := resend.changes
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, first.mpr, .inl rfl, rfl, rfl⟩
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fun _ => first.mpr rfl, .inr rfl, duplicateEcnState_hold _, rfl⟩

end TcpEffect
