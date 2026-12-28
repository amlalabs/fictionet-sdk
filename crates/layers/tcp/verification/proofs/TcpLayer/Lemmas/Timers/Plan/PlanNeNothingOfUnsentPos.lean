import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Plan.PlanFirstTotal
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)
open TcpLayerTopTimersTickRow (seq_sub0_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersPlan

section PlanTotal

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `output.Conn.plan` sub-function totality -/

/-- Whether our FIN has been sent (`Fin::Sent`); `plan_ecn_hold` puts FIN
only on a FIN already sent (RFC 3168 section 6.1.2: no new packet under the
ECN timer hold). -/
def finSent (c : conn.Conn B E) : Bool :=
  match c.incarnation.send.fin with
  | conn.Fin.Sent _ => true
  | _ => false

private theorem finSent_eq_finAlreadySent (c : conn.Conn B E) :
    finSent c = TcpEffect.finAlreadySent c.incarnation.send.fin := by
  unfold finSent TcpEffect.finAlreadySent
  cases c.incarnation.send.fin <;> rfl

/-- `plan_ecn_hold` with its `Fin` match folded into `finSent` (the
translation rebuilds `self` with the same `fin`). -/
theorem plan_ecn_hold_eq (self : conn.Conn B E) (unsent : U64) :
    output.Conn.plan_ecn_hold iR iM eR eM self unsent = (do
    let mss ←
      output.Conn.data_mss_cold iR
        iM eR
        eM self
    let ts_room ←
      output.Conn.ts_byte_room iR
        iM eR
        eM self
    let retransmit_room ←
      seq.sub0 self.incarnation.send.max self.incarnation.send.next
    if (((retransmit_room > 0#u64) && (unsent > 0#u64)) && (mss > 0#u64)) &&
      (ts_room > 0#u64)
    then
      let i ←
        output.Conn.sendable_unsent iR
          iM eR
          eM
          self unsent mss
      let i1 ← seq.min64 i retransmit_room
      let text ← seq.min64 i1 ts_room
      if text > 0#u64
      then
        let b ←
          output.Conn.fin_goes iR
            iM eR
            eM
            self text unsent
        let flags ← lift (arrive.ACK ||| arrive.PSH)
        if (finSent self) && b
        then
          let flags1 ← lift (flags ||| arrive.FIN)
          ok (output.Planned.Segment
            { seq := self.incarnation.send.next, text, flags := flags1 })
        else
          ok (output.Planned.Segment
            { seq := self.incarnation.send.next, text, flags })
      else
        let b ←
          output.Conn.fin_goes iR
            iM eR
            eM
            self 0#u64 unsent
        if (finSent self) && b
        then
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment
            { seq := self.incarnation.send.next, text := 0#u64, flags := i2 })
        else
          let b1 ←
            match self.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b1 && (self.incarnation.send.max = self.incarnation.send.una)) &&
            (¬ self.incarnation.ack_owed)
          then
            let i2 ← self.incarnation.send.next - 1#u64
            ok (output.Planned.Segment
              { seq := i2, text := 0#u64, flags := arrive.ACK })
          else
            let o ←
              output.Conn.plan_ack iR
                iM eR
                eM
                self
            match o with
            | none =>
              if unsent > 0#u64
              then ok output.Planned.Held
              else
                let waits ← output.Conn.fin_unsent iR iM eR eM self
                if waits
                then ok output.Planned.Held
                else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)
    else
      let b ←
        output.Conn.fin_goes iR
          iM eR
          eM
          self 0#u64 unsent
      if (finSent self) && b
      then
        let i ← lift (arrive.ACK ||| arrive.FIN)
        ok (output.Planned.Segment
          { seq := self.incarnation.send.next, text := 0#u64, flags := i })
      else
        let b1 ←
          match self.incarnation.keep_alive_owed with
          | conn.KeepAlive.No => ok false
          | conn.KeepAlive.Owed => ok true
        if (b1 && (self.incarnation.send.max = self.incarnation.send.una)) && (¬
          self.incarnation.ack_owed)
        then
          let i ← self.incarnation.send.next - 1#u64
          ok (output.Planned.Segment
            { seq := i, text := 0#u64, flags := arrive.ACK })
        else
          let o ←
            output.Conn.plan_ack iR
              iM eR
              eM
              self
          match o with
          | none =>
            if unsent > 0#u64
            then ok output.Planned.Held
            else
              let waits ← output.Conn.fin_unsent iR iM eR eM self
              if waits
              then ok output.Planned.Held
              else ok output.Planned.Nothing
          | some p => ok (output.Planned.Segment p)) := by
  rw [TcpEffect.plan_ecn_hold_eq]
  simp only [finSent_eq_finAlreadySent]
  rfl

theorem plan_ecn_hold_total (row : conn.Conn B E) (unsent : U64)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val +
      max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) :
    ∃ p, output.Conn.plan_ecn_hold iR iM eR eM row unsent = ok p := by
  obtain ⟨mss, hmss, _⟩ := data_mss_cold_total iR iM eR eM row
  obtain ⟨tsr, htsr⟩ := ts_byte_room_total iR iM eR eM row
  obtain ⟨rr, hrr, _⟩ := sub0_exists row.incarnation.send.max row.incarnation.send.next
  have htail : ∃ out, TcpEffect.PlanEcnHoldTail iR iM eR eM row unsent out := by
    obtain ⟨bf, hbf⟩ := fin_goes_total iR iM eR eM row 0#u64 unsent
    by_cases hfin : (TcpEffect.finAlreadySent row.incarnation.send.fin && bf) = true
    · exact ⟨_, .bare_fin hbf hfin⟩
    · have hno_fin : (TcpEffect.finAlreadySent row.incarnation.send.fin && bf) = false :=
        Bool.eq_false_iff.mpr hfin
      by_cases hka : TcpEffect.ecnHoldKeepAliveGuard row = true
      · obtain ⟨s1, hs1, _⟩ := ok_of_spec (UScalar.sub_spec (x := row.incarnation.send.next) (y := 1#u64) (by scalar_tac))
        exact ⟨_, .keep_alive hbf hno_fin hka hs1⟩
      · have hno_ka : TcpEffect.ecnHoldKeepAliveGuard row = false := Bool.eq_false_iff.mpr hka
        obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM row
        cases o with
        | some p => exact ⟨_, .ack hbf hno_fin hno_ka ho⟩
        | none => exact ⟨_, .no_ack hbf hno_fin hno_ka ho⟩
  by_cases hcan : TcpEffect.ecnHoldCanSend rr unsent mss tsr = true
  · obtain ⟨su, hsu⟩ := sendable_unsent_total iR iM eR eM row unsent mss hwin hu2
    obtain ⟨m1, hm1, _⟩ := TcpEffect.min64_exists su rr
    obtain ⟨txt, htxt, _⟩ := TcpEffect.min64_exists m1 tsr
    by_cases hpos : txt > 0#u64
    · obtain ⟨bf, hbf⟩ := fin_goes_total iR iM eR eM row txt unsent
      exact ⟨_, (TcpEffect.plan_ecn_hold_effect iR iM eR eM row unsent _).mpr
        (.data hmss htsr hrr hcan hsu hm1 htxt hpos hbf)⟩
    · obtain ⟨out, ht⟩ := htail
      exact ⟨out, (TcpEffect.plan_ecn_hold_effect iR iM eR eM row unsent out).mpr
        (.zero_text hmss htsr hrr hcan hsu hm1 htxt hpos ht)⟩
  · have hncan : TcpEffect.ecnHoldCanSend rr unsent mss tsr = false := Bool.eq_false_iff.mpr hcan
    obtain ⟨out, ht⟩ := htail
    exact ⟨out, (TcpEffect.plan_ecn_hold_effect iR iM eR eM row unsent out).mpr
      (.no_room hmss htsr hrr hncan ht)⟩

theorem plan_new_tx_total (row : conn.Conn B E) (unsent : U64) (counted : Bool)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val +
      max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) :
    ∃ p, output.Conn.plan_new_tx iR iM eR eM row unsent counted = ok p := by
  by_cases hhold : row.incarnation.ecn.timer_hold = true
  · obtain ⟨out, hout⟩ := plan_ecn_hold_total iR iM eR eM row unsent hnext hwin hu2
    exact ⟨out, (TcpEffect.plan_new_tx_effect iR iM eR eM row unsent counted out).mpr (.ecn_hold hhold hout)⟩
  · have hno_hold : row.incarnation.ecn.timer_hold = false := Bool.eq_false_iff.mpr hhold
    obtain ⟨mss, hmss, _⟩ := data_mss_cold_total iR iM eR eM row
    obtain ⟨tsr, htsr⟩ := ts_byte_room_total iR iM eR eM row
    obtain ⟨epHolds, heph⟩ : ∃ h, output.Conn.ep_holds_new iR iM eR eM row = ok h :=
      ⟨_, TcpLayerSegmentOut.ep_holds_new_spec iR iM eR eM row⟩
    obtain ⟨epRep, hepr⟩ : ∃ h, output.Conn.ep_repairing iR iM eR eM row = ok h :=
      ⟨_, TcpLayerSegmentOut.ep_repairing_spec iR iM eR eM row⟩
    have htail : ∃ out, TcpEffect.PlanNewTxTail iR iM eR eM row unsent mss tsr epHolds out := by
      obtain ⟨pr, hpr⟩ := TcpLayerTier1.reached_ok row.incarnation.timers.persist row.now
      by_cases hp : TcpEffect.planNewTxPersistGuard row unsent mss tsr epHolds pr = true
      · obtain ⟨ft, hft⟩ := fits_total iR iM eR eM row unsent mss hwin
        obtain ⟨mft, hmft, _⟩ := TcpEffect.min64_exists ft tsr
        exact ⟨_, .persist_probe hpr hp hft hmft⟩
      · have hnp : TcpEffect.planNewTxPersistGuard row unsent mss tsr epHolds pr = false :=
          Bool.eq_false_iff.mpr hp
        by_cases hka : TcpEffect.planNewTxKeepAliveGuard row = true
        · obtain ⟨s1, hs1, _⟩ := ok_of_spec (UScalar.sub_spec (x := row.incarnation.send.next) (y := 1#u64) (by scalar_tac))
          exact ⟨_, .keep_alive hpr hnp hka hs1⟩
        · have hnka : TcpEffect.planNewTxKeepAliveGuard row = false := Bool.eq_false_iff.mpr hka
          obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM row
          cases o with
          | some p => exact ⟨_, .ack hpr hnp hnka ho⟩
          | none => exact ⟨_, .no_ack hpr hnp hnka ho⟩
    by_cases hcan : TcpEffect.planNewTxCanSend row unsent epHolds epRep = true
    · have htext : ∃ text, TcpEffect.PlanNewTxText iR iM eR eM row unsent counted mss tsr text := by
        by_cases hroom : TcpEffect.planNewTxHasRoom unsent tsr = true
        · obtain ⟨su, hsu⟩ := sendable_pick_total iR iM eR eM row counted unsent mss hiss hwin hu2
          obtain ⟨raw, hraw, _⟩ := TcpEffect.min64_exists su tsr
          by_cases hfs : (TcpEffect.planNewTxInFast row && TcpEffect.planNewTxInSack row) = true
          · obtain ⟨pc, hpc, _⟩ := sub0_exists row.incarnation.congestion.cwnd row.incarnation.send_cold.sack_resent
            obtain ⟨pw, hpw, _⟩ := TcpEffect.min64_exists row.incarnation.send.window pc
            obtain ⟨pr, hpr, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una pw) row.incarnation.send.next
            obtain ⟨cr, hcr, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una pc) row.incarnation.send.next
            by_cases hfull : cr < row.incarnation.congestion.mss
            · exact ⟨0#u64, .sack_cwnd_full hroom hsu hraw hfs hpc hpw hpr hcr hfull⟩
            · obtain ⟨cap, hcap, _⟩ := TcpEffect.min64_exists raw pr
              exact ⟨cap, .sack_capped hroom hsu hraw hfs hpc hpw hpr hcr hfull hcap⟩
          · exact ⟨raw, .direct hroom hsu hraw (Bool.eq_false_iff.mpr hfs)⟩
        · exact ⟨0#u64, .no_room (Bool.eq_false_iff.mpr hroom)⟩
      obtain ⟨text, htxt⟩ := htext
      obtain ⟨fin, hfin⟩ := fin_goes_total iR iM eR eM row text unsent
      by_cases hemit : text > 0#u64 ∨ fin = true
      · exact ⟨_, (TcpEffect.plan_new_tx_effect iR iM eR eM row unsent counted _).mpr
          (.send hno_hold hmss htsr heph hepr hcan htxt hfin hemit)⟩
      · have htz : ¬ text > 0#u64 := fun h => hemit (Or.inl h)
        have hff : fin = false := Bool.eq_false_iff.mpr (fun h => hemit (Or.inr h))
        rw [hff] at hfin
        obtain ⟨out, ht⟩ := htail
        exact ⟨out, (TcpEffect.plan_new_tx_effect iR iM eR eM row unsent counted out).mpr
          (.zero_text hno_hold hmss htsr heph hepr hcan htxt hfin htz ht)⟩
    · have hncan : TcpEffect.planNewTxCanSend row unsent epHolds epRep = false :=
        Bool.eq_false_iff.mpr hcan
      obtain ⟨out, ht⟩ := htail
      exact ⟨out, (TcpEffect.plan_new_tx_effect iR iM eR eM row unsent counted out).mpr
        (.held_by_ep hno_hold hmss htsr heph hepr hncan ht)⟩

theorem zero_output_tail_not_held (row : conn.Conn B E)
    (run : (do
      let keep ← match row.incarnation.keep_alive_owed with
        | .No => ok false
        | .Owed => ok true
      if (keep && (row.incarnation.send.max = row.incarnation.send.una)) && (¬ row.incarnation.ack_owed) then
        let seq ← row.incarnation.send.next - 1#u64
        ok (output.Planned.Segment { seq := seq, text := 0#u64, flags := arrive.ACK })
      else
        let ack ← output.Conn.plan_ack iR iM eR eM row
        match ack with
        | none => ok output.Planned.Nothing
        | some plan => ok (output.Planned.Segment plan)) = ok output.Planned.Held) : False := by
  obtain ⟨keep, _, run⟩ := bind_ok_inv run
  split at run
  · obtain ⟨seq, _, run⟩ := bind_ok_inv run
    cases ok_inj run
  · obtain ⟨ack, _, run⟩ := bind_ok_inv run
    cases ack <;> cases ok_inj run

theorem plan_ecn_hold_zero_held (row : conn.Conn B E)
    (run : output.Conn.plan_ecn_hold iR iM eR eM row 0#u64 = ok output.Planned.Held) :
    TcpEffect.finUnsent row = true := by
  have htail : ∀ {out}, TcpEffect.PlanEcnHoldTail iR iM eR eM row 0#u64 out →
      out = output.Planned.Held → TcpEffect.finUnsent row = true := by
    intro out ht heq
    cases ht with
    | bare_fin => cases heq
    | keep_alive => cases heq
    | ack => cases heq
    | no_ack =>
      by_contra fin
      rw [TcpEffect.waitsWith_eq_false.mpr ⟨rfl, Bool.eq_false_iff.mpr fin⟩] at heq
      cases heq
  cases (TcpEffect.plan_ecn_hold_effect iR iM eR eM row 0#u64 output.Planned.Held).mp run with
  | zero_text _ _ _ _ _ _ _ _ tail_run => exact htail tail_run rfl
  | no_room _ _ _ _ tail_run => exact htail tail_run rfl

end PlanTotal

section AckNotNothing

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `ack_owed = true` implies `plan ≠ Nothing` -/

private theorem plan_ecn_hold_ack_owed (row : conn.Conn B E) (u : U64) (p : output.Planned)
    (h : output.Conn.plan_ecn_hold iR iM eR eM row u = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  have htail : ∀ {out}, TcpEffect.PlanEcnHoldTail iR iM eR eM row u out →
      ∃ pl, out = output.Planned.Segment pl := by
    intro out ht
    cases ht with
    | bare_fin => exact ⟨_, rfl⟩
    | keep_alive => exact ⟨_, rfl⟩
    | ack => exact ⟨_, rfl⟩
    | no_ack _ _ _ ack_none =>
      obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM row
      rw [ack_none] at ho'
      obtain rfl := ok_inj ho'
      obtain ⟨pl, hpl⟩ := hsome ha h1 h2 h3
      cases hpl
  cases (TcpEffect.plan_ecn_hold_effect iR iM eR eM row u p).mp h with
  | data => exact ⟨_, rfl⟩
  | zero_text _ _ _ _ _ _ _ _ tail_run => exact htail tail_run
  | no_room _ _ _ _ tail_run => exact htail tail_run

theorem plan_new_tx_ack_owed (row : conn.Conn B E) (u : U64) (counted : Bool)
    (p : output.Planned)
    (h : output.Conn.plan_new_tx iR iM eR eM row u counted = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  have htail : ∀ {mss tsRoom epHolds out},
      TcpEffect.PlanNewTxTail iR iM eR eM row u mss tsRoom epHolds out →
      ∃ pl, out = output.Planned.Segment pl := by
    intro mss tsRoom epHolds out ht
    cases ht with
    | persist_probe => exact ⟨_, rfl⟩
    | keep_alive => exact ⟨_, rfl⟩
    | ack => exact ⟨_, rfl⟩
    | no_ack _ _ _ ack_none =>
      obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM row
      rw [ack_none] at ho'
      obtain rfl := ok_inj ho'
      obtain ⟨pl, hpl⟩ := hsome ha h1 h2 h3
      cases hpl
  cases (TcpEffect.plan_new_tx_effect iR iM eR eM row u counted p).mp h with
  | ecn_hold _ hecn => exact plan_ecn_hold_ack_owed iR iM eR eM row u p hecn ha h1 h2 h3
  | send => exact ⟨_, rfl⟩
  | zero_text _ _ _ _ _ _ _ _ _ tail_run => exact htail tail_run
  | held_by_ep _ _ _ _ _ _ tail_run => exact htail tail_run

end AckNotNothing

/-- When `row` is in an open state (`Established`..`LastAck`) and text or the FIN is
still to go, `output.Conn.plan` NEVER returns `Planned.Nothing` (it returns `Segment`
or `Held`). -/
theorem plan_ne_nothing_of_waits {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (u : U64)
    (hst : row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 ∨
      row.incarnation.state = .CloseWait ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck)
    (hu : conn.Conn.unsent iR iM eR eM row = ok u) (waits : TcpEffect.waitsWith row u = true)
    (hplan : output.Conn.plan iR iM eR eM row = ok output.Planned.Nothing) :
    False := by
  have hnew_ne : ∀ (c1 : conn.Conn B E),
      conn.Conn.unsent iR iM eR eM c1 = ok u → TcpEffect.waitsWith c1 u = true →
      output.Conn.plan_no_resend iR iM eR eM c1 = ok output.Planned.Nothing → False := by
    intro c1 hu1 waits h
    have text_ne : ∀ (c2 : conn.Conn B E) (text : U64), TcpEffect.waitsWith c2 u = true →
        output.Conn.plan_new_text iR iM eR eM c2 u text = ok output.Planned.Nothing → False := by
      intro c2 text waits h
      have hsub : ∀ {out}, TcpEffect.PlanNewTextRun iR iM eR eM c2 u text out →
          out = output.Planned.Nothing → False := by
        intro out ht heq
        cases ht with
        | segment => cases heq
        | persist => cases heq
        | keep_alive => cases heq
        | ack => cases heq
        | no_ack => rw [waits] at heq; cases heq
      exact hsub ((TcpEffect.plan_new_text_effect iR iM eR eM c2 u text output.Planned.Nothing).mp h) rfl
    have tx_ne : ∀ (c2 : conn.Conn B E) (counted : Bool), TcpEffect.waitsWith c2 u = true →
        output.Conn.plan_new_tx iR iM eR eM c2 u counted = ok output.Planned.Nothing → False := by
      intro c2 counted waits h
      have htail : ∀ {mss tsRoom epHolds out},
          TcpEffect.PlanNewTxTail iR iM eR eM c2 u mss tsRoom epHolds out →
          out = output.Planned.Nothing → False := by
        intro mss tsRoom epHolds out ht heq
        cases ht with
        | persist_probe => cases heq
        | keep_alive => cases heq
        | ack => cases heq
        | no_ack => rw [waits] at heq; cases heq
      have hecn : output.Conn.plan_ecn_hold iR iM eR eM c2 u = ok output.Planned.Nothing → False := by
        intro he
        have hecn_tail : ∀ {out}, TcpEffect.PlanEcnHoldTail iR iM eR eM c2 u out →
            out = output.Planned.Nothing → False := by
          intro out ht heq
          cases ht with
          | bare_fin => cases heq
          | keep_alive => cases heq
          | ack => cases heq
          | no_ack => rw [waits] at heq; cases heq
        cases (TcpEffect.plan_ecn_hold_effect iR iM eR eM c2 u output.Planned.Nothing).mp he with
        | zero_text _ _ _ _ _ _ _ _ tail_run => exact hecn_tail tail_run rfl
        | no_room _ _ _ _ tail_run => exact hecn_tail tail_run rfl
      cases (TcpEffect.plan_new_tx_effect iR iM eR eM c2 u counted output.Planned.Nothing).mp h with
      | ecn_hold _ he => exact hecn he
      | zero_text _ _ _ _ _ _ _ _ _ tail_run => exact htail tail_run rfl
      | held_by_ep _ _ _ _ _ _ tail_run => exact htail tail_run rfl
    have cold_ne : output.Conn.plan_new_cold iR iM eR eM c1 u = ok output.Planned.Nothing → False := by
      intro h
      match (TcpEffect.plan_new_cold_effect iR iM eR eM c1 u output.Planned.Nothing).mp h with
      | .initial (initial_ok := hinit) .. =>
        match (TcpEffect.plan_new_initial_effect iR iM eR eM c1 u output.Planned.Nothing).mp hinit with
        | .cold_tx (tx_ok := htx) .. => exact tx_ne c1 true waits htx
        | .hot_pos (text := text) (text_ok := htxt) .. => exact text_ne c1 text waits htxt
        | .hot_zero (text_ok := htxt) .. => exact text_ne c1 0#u64 waits htxt
      | .tx (tx_ok := htx) .. => exact tx_ne c1 false waits htx
    match (TcpEffect.plan_no_resend_effect iR iM eR eM c1 output.Planned.Nothing).mp h with
    | .ack_only (unsent_zero := hz) (no_fin := absent) .. =>
      rw [hz] at hu1
      obtain rfl := ok_inj hu1
      rw [TcpEffect.waitsWith_of_fin_none absent] at waits
      exact absurd waits (by decide)
    | .cold (unsent := u1) (unsent_ok := hu') (cold_ok := hcold) .. =>
      rw [hu'] at hu1
      rw [show u1 = u from ok_inj hu1] at hcold
      exact cold_ne hcold
    | .warm_zero (unsent_zero := hz) (text_ok := htxt) .. =>
      rw [hz] at hu1
      obtain rfl := ok_inj hu1
      exact text_ne c1 0#u64 waits htxt
    | .warm_pos (unsent := u1) (text := text) (unsent_ok := hu') (text_ok := htxt) .. =>
      rw [hu'] at hu1
      rw [show u1 = u from ok_inj hu1] at htxt
      exact text_ne c1 text waits htxt
  have opened : TcpEffect.Opened row.incarnation.state := by
    rcases hst with h | h | h | h | h | h <;> simp [TcpEffect.Opened, h]
  rw [TcpEffect.plan_of_opened _ _ _ _ opened] at hplan
  cases (TcpEffect.plan_open_effect iR iM eR eM row _).mp hplan with
  | syn hni ho hopen =>
    rw [TcpEffect.plan_syn_at_iss _ _ _ _ _ hni] at ho
    obtain rfl := ok_inj ho
    rw [TcpEffect.segment_or_nothing_eq] at hopen; cases ok_inj hopen
  | fresh _ _ _ hopen => exact hnew_ne row hu waits hopen
  | owed _ _ hopen =>
    cases (TcpEffect.plan_owed_effect iR iM eR eM row output.Planned.Nothing).mp hopen with
    | none _ hnew => exact hnew_ne row hu waits hnew

#print axioms plan_ne_nothing_of_waits

end TcpLayerTopTimersPlan
