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
            else ok output.Planned.Nothing
          | some p => ok (output.Planned.Segment p)) := by
  unfold output.Conn.plan_ecn_hold
  have e : ∀ f, self.incarnation.send.fin = f →
      ({ self with incarnation := { self.incarnation with
          send := { self.incarnation.send with fin := f } } } : conn.Conn B E) = self := by
    intro f h; subst h; rfl
  cases hf : self.incarnation.send.fin <;> simp only [finSent, hf, bind_ok, bind_tc_ok, uncurry_apply_pair, e _ hf] <;> rfl

theorem plan_ecn_hold_total (row : conn.Conn B E) (unsent : U64)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) :
    ∃ p, output.Conn.plan_ecn_hold iR iM eR eM row unsent = ok p := by
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq]
  obtain ⟨mss, hmss, _⟩ := data_mss_cold_total iR iM eR eM row
  obtain ⟨tsr, htsr⟩ := ts_byte_room_total iR iM eR eM row
  obtain ⟨rr, hrr, _⟩ := sub0_exists row.incarnation.send.max row.incarnation.send.next
  rw [hmss, bind_ok, htsr, bind_ok, hrr, bind_ok]
  have htail : ∃ p, (do
      let b ← output.Conn.fin_goes iR iM eR eM row 0#u64 unsent
      if finSent row && b then
        let i ← lift (arrive.ACK ||| arrive.FIN)
        ok (output.Planned.Segment { seq := row.incarnation.send.next, text := 0#u64, flags := i })
      else
        let b2 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
        if (b2 && (row.incarnation.send.max = row.incarnation.send.una)) && (¬ row.incarnation.ack_owed) then
          let i ← row.incarnation.send.next - 1#u64
          ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
        else
          let o ← output.Conn.plan_ack iR iM eR eM row
          match o with
          | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
          | some p => ok (output.Planned.Segment p)) = ok p := by
    obtain ⟨bf, hbf⟩ := fin_goes_total iR iM eR eM row 0#u64 unsent
    rw [hbf, bind_ok]
    split
    · simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    · cases row.incarnation.keep_alive_owed <;> (
        simp only [bind_ok]
        split
        · obtain ⟨s1, hs1, _⟩ := ok_of_spec (UScalar.sub_spec (x := row.incarnation.send.next) (y := 1#u64) (by scalar_tac))
          exact ⟨output.Planned.Segment { seq := s1, text := 0#u64, flags := arrive.ACK }, by simp [hs1]⟩
        · obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM row
          rw [ho, bind_ok]
          cases o with
          | some p => exact ⟨output.Planned.Segment p, rfl⟩
          | none =>
            by_cases hu : unsent > 0#u64
            · exact ⟨output.Planned.Held, by simp [hu]⟩
            · exact ⟨output.Planned.Nothing, by simp [hu]⟩)
  split
  · obtain ⟨su, hsu⟩ := sendable_unsent_total iR iM eR eM row unsent mss hwin hu2
    obtain ⟨m1, hm1, _⟩ := TcpEffect.min64_exists su rr
    obtain ⟨txt, htxt, _⟩ := TcpEffect.min64_exists m1 tsr
    rw [hsu, bind_ok, hm1, bind_ok, htxt, bind_ok]
    split
    · obtain ⟨bf, hbf⟩ := fin_goes_total iR iM eR eM row txt unsent
      rw [hbf, bind_ok]; simp only [lift, bind_ok]
      split <;> exact ⟨_, rfl⟩
    · exact htail
  · exact htail

theorem plan_new_tx_total (row : conn.Conn B E) (unsent : U64) (counted : Bool)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hnext : 1 ≤ row.incarnation.send.next.val)
    (hwin : row.incarnation.send.una.val + row.incarnation.send.window.val ≤ U64.max)
    (hu2 : 2 * unsent.val ≤ U64.max) :
    ∃ p, output.Conn.plan_new_tx iR iM eR eM row unsent counted = ok p := by
  unfold output.Conn.plan_new_tx
  cases row.incarnation.ecn.timer_hold with
  | true =>
    simp only [↓reduceIte]
    exact plan_ecn_hold_total iR iM eR eM row unsent hnext hwin hu2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨mss, hmss, _⟩ := data_mss_cold_total iR iM eR eM row
    obtain ⟨tsr, htsr⟩ := ts_byte_room_total iR iM eR eM row
    rw [hmss, bind_ok, htsr, bind_ok]
    have htail : ∀ (r0 : conn.Conn B E) (in_fast hold : Bool),
        r0.incarnation.send = row.incarnation.send → r0.incarnation.timers = row.incarnation.timers → r0.now = row.now →
        r0.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed →
        ∃ p, (do
          let b ← seq.reached row.incarnation.timers.persist row.now
          if (((((¬ (in_fast && hold)) && b) && (row.incarnation.send.max = row.incarnation.send.una)) && (unsent > 0#u64)) && (mss >
            0#u64)) && (tsr > 0#u64) then
            let i ← output.Conn.fits iR iM eR eM r0 unsent mss
            let fits ← seq.min64 i tsr
            let i1 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64 then
              ok (output.Planned.Segment { seq := r0.incarnation.send.next, text := fits, flags := i1 })
            else
              ok (output.Planned.Segment { seq := r0.incarnation.send.next, text := 1#u64, flags := i1 })
          else
            let b1 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
            if (b1 && (r0.incarnation.send.max = r0.incarnation.send.una)) && (¬ r0.incarnation.ack_owed) then
              let i ← r0.incarnation.send.next - 1#u64
              ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
            else
              let o ← output.Conn.plan_ack iR iM eR eM r0
              match o with
              | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)) = ok p := by
      intro r0 in_fast hold hs ht hn hk
      obtain ⟨b, hb⟩ := TcpLayerTier1.reached_ok row.incarnation.timers.persist row.now
      rw [hb, bind_ok]
      split
      · obtain ⟨ft, hft⟩ := fits_total iR iM eR eM r0 unsent mss (by rw [hs]; exact hwin)
        obtain ⟨mft, hmft, _⟩ := TcpEffect.min64_exists ft tsr
        rw [hft, bind_ok, hmft, bind_ok]; simp only [lift, bind_ok]
        split <;> exact ⟨_, rfl⟩
      · cases row.incarnation.keep_alive_owed <;> (
          simp only [bind_ok]
          split
          · obtain ⟨s1, hs1, _⟩ := ok_of_spec (UScalar.sub_spec (x := r0.incarnation.send.next) (y := 1#u64) (by rw [hs]; scalar_tac))
            exact ⟨output.Planned.Segment { seq := s1, text := 0#u64, flags := arrive.ACK }, by simp [hs1]⟩
          · obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM r0
            rw [ho, bind_ok]
            cases o with
            | some p => exact ⟨output.Planned.Segment p, rfl⟩
            | none =>
              by_cases hu : unsent > 0#u64
              · exact ⟨output.Planned.Held, by simp [hu]⟩
              · exact ⟨output.Planned.Nothing, by simp [hu]⟩)
    have hrec : ∀ (r : congestion.Recovery) (in_fast : Bool),
        ∃ p, (do
          let hold ← output.Conn.ep_holds_new iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } }
          let rep ← output.Conn.ep_repairing iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } }
          (if (¬ (in_fast && hold)) || (((unsent = 0#u64) && (¬ rep)) &&
              (row.incarnation.send_cold.ep_seg_sent < row.incarnation.send_cold.ep_seg_budget)) then
          do
            let (s, r1, text) ←
              if (unsent > 0#u64) && (tsr > 0#u64) then
                do
                let i ← (if counted then output.Conn.sendable_counted iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } unsent mss else output.Conn.sendable_unsent iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } unsent mss)
                let raw ← seq.min64 i tsr
                let (r2, b) ← match row.incarnation.congestion.repair with | congestion.Repair.Partial => ok (congestion.Repair.Partial, false) | congestion.Repair.Sack => ok (congestion.Repair.Sack, true)
                let (s1, i1) ←
                  if in_fast && b then
                    do
                    let pipe_cwnd ← seq.sub0 row.incarnation.congestion.cwnd row.incarnation.send_cold.sack_resent
                    let pipe_win ← seq.min64 row.incarnation.send.window pipe_cwnd
                    let i2 ← lift (core.num.U64.saturating_add row.incarnation.send.una pipe_win)
                    let pipe_room ← seq.sub0 i2 row.incarnation.send.next
                    let cwnd_start ← lift (core.num.U64.saturating_add row.incarnation.send.una pipe_cwnd)
                    let cwnd_room ← seq.sub0 cwnd_start row.incarnation.send.next
                    let text1 ← if cwnd_room < row.incarnation.congestion.mss then ok 0#u64 else seq.min64 raw pipe_room
                    ok (row.incarnation.send, text1)
                  else ok (row.incarnation.send, raw)
                ok (s1, r2, i1)
              else ok (row.incarnation.send, row.incarnation.congestion.repair, 0#u64)
            let fin ← output.Conn.fin_goes iR iM eR eM { row with incarnation.send := s, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } } text unsent
            if (text > 0#u64) || fin then
              let flags ← if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK
              if fin then
                let flags1 ← lift (flags ||| arrive.FIN)
                ok (output.Planned.Segment { seq := s.next, text, flags := flags1 })
              else ok (output.Planned.Segment { seq := s.next, text, flags })
            else
              let b ← seq.reached row.incarnation.timers.persist row.now
              if (((((¬ (in_fast && hold)) && b) && (s.max = s.una)) && (unsent > 0#u64)) && (mss >
                0#u64)) && (tsr > 0#u64) then
                let i ← output.Conn.fits iR iM eR eM { row with incarnation.send := s, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } } unsent mss
                let fits ← seq.min64 i tsr
                let i1 ← lift (arrive.ACK ||| arrive.PSH)
                if fits > 0#u64 then
                  ok (output.Planned.Segment { seq := s.next, text := fits, flags := i1 })
                else
                  ok (output.Planned.Segment { seq := s.next, text := 1#u64, flags := i1 })
              else
                let b1 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
                if (b1 && (s.max = s.una)) && (¬ row.incarnation.ack_owed) then
                  let i ← s.next - 1#u64
                  ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
                else
                  let o ← output.Conn.plan_ack iR iM eR eM { row with incarnation.send := s, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } }
                  match o with
                  | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
                  | some p => ok (output.Planned.Segment p)
        else
          do
            let b ← seq.reached row.incarnation.timers.persist row.now
            if (((((¬ (in_fast && hold)) && b) && (row.incarnation.send.max = row.incarnation.send.una)) && (unsent > 0#u64)) && (mss >
              0#u64)) && (tsr > 0#u64) then
              let i ← output.Conn.fits iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } unsent mss
              let fits ← seq.min64 i tsr
              let i1 ← lift (arrive.ACK ||| arrive.PSH)
              if fits > 0#u64 then
                ok (output.Planned.Segment { seq := row.incarnation.send.next, text := fits, flags := i1 })
              else
                ok (output.Planned.Segment { seq := row.incarnation.send.next, text := 1#u64, flags := i1 })
            else
              let b1 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
              if (b1 && (row.incarnation.send.max = row.incarnation.send.una)) && (¬ row.incarnation.ack_owed) then
                let i ← row.incarnation.send.next - 1#u64
                ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
              else
                let o ← output.Conn.plan_ack iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } }
                match o with
                | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
                | some p => ok (output.Planned.Segment p))) = ok p := by
      intro r in_fast
      obtain ⟨hold, hhold⟩ : ∃ h, output.Conn.ep_holds_new iR iM eR eM
          { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } = ok h :=
        ⟨_, TcpLayerSegmentOut.ep_holds_new_spec iR iM eR eM _⟩
      obtain ⟨rep, hrep⟩ : ∃ h, output.Conn.ep_repairing iR iM eR eM
          { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } = ok h :=
        ⟨_, TcpLayerSegmentOut.ep_repairing_spec iR iM eR eM _⟩
      rw [hhold, bind_ok, hrep, bind_ok]
      split
      · have htxt : ∃ (r1 : congestion.Repair) (text : U64),
            (if (unsent > 0#u64) && (tsr > 0#u64) then
              do
              let i ← (if counted then output.Conn.sendable_counted iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } unsent mss else output.Conn.sendable_unsent iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } unsent mss)
              let raw ← seq.min64 i tsr
              let (r2, b) ← match row.incarnation.congestion.repair with | congestion.Repair.Partial => ok (congestion.Repair.Partial, false) | congestion.Repair.Sack => ok (congestion.Repair.Sack, true)
              let (s1, i1) ←
                if in_fast && b then
                  do
                  let pipe_cwnd ← seq.sub0 row.incarnation.congestion.cwnd row.incarnation.send_cold.sack_resent
                  let pipe_win ← seq.min64 row.incarnation.send.window pipe_cwnd
                  let i2 ← lift (core.num.U64.saturating_add row.incarnation.send.una pipe_win)
                  let pipe_room ← seq.sub0 i2 row.incarnation.send.next
                  let cwnd_start ← lift (core.num.U64.saturating_add row.incarnation.send.una pipe_cwnd)
                  let cwnd_room ← seq.sub0 cwnd_start row.incarnation.send.next
                  let text1 ← if cwnd_room < row.incarnation.congestion.mss then ok 0#u64 else seq.min64 raw pipe_room
                  ok (row.incarnation.send, text1)
                else ok (row.incarnation.send, raw)
              ok (s1, r2, i1)
            else ok (row.incarnation.send, row.incarnation.congestion.repair, 0#u64)) = ok (row.incarnation.send, r1, text) := by
          split
          · obtain ⟨su, hsu⟩ := sendable_pick_total iR iM eR eM { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } counted unsent mss hiss hwin hu2
            obtain ⟨raw, hraw, _⟩ := TcpEffect.min64_exists su tsr
            rw [hsu, bind_ok, hraw, bind_ok]
            cases hrep : row.incarnation.congestion.repair with
            | Partial =>
              rw [bind_ok]; simp only [uncurry_apply_pair]
              split
              · obtain ⟨pc, hpc, _⟩ := sub0_exists row.incarnation.congestion.cwnd row.incarnation.send_cold.sack_resent
                obtain ⟨pw, hpw, _⟩ := TcpEffect.min64_exists row.incarnation.send.window pc
                obtain ⟨pr, hpr, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una pw) row.incarnation.send.next
                obtain ⟨cr, hcr, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una pc) row.incarnation.send.next
                obtain ⟨t1, ht1, _⟩ := TcpEffect.min64_exists raw pr
                refine ⟨congestion.Repair.Partial, if cr < row.incarnation.congestion.mss then 0#u64 else t1, ?_⟩
                rw [hpc, bind_ok, hpw, bind_ok]; simp only [lift, bind_ok]
                rw [hpr, bind_ok, hcr, bind_ok]
                by_cases hroom : cr < row.incarnation.congestion.mss <;> simp [hroom, ht1]
              · exact ⟨congestion.Repair.Partial, raw, by rw [bind_ok]; rfl⟩
            | Sack =>
              rw [bind_ok]; simp only [uncurry_apply_pair]
              split
              · obtain ⟨pc, hpc, _⟩ := sub0_exists row.incarnation.congestion.cwnd row.incarnation.send_cold.sack_resent
                obtain ⟨pw, hpw, _⟩ := TcpEffect.min64_exists row.incarnation.send.window pc
                obtain ⟨pr, hpr, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una pw) row.incarnation.send.next
                obtain ⟨cr, hcr, _⟩ := sub0_exists (core.num.U64.saturating_add row.incarnation.send.una pc) row.incarnation.send.next
                obtain ⟨t1, ht1, _⟩ := TcpEffect.min64_exists raw pr
                refine ⟨congestion.Repair.Sack, if cr < row.incarnation.congestion.mss then 0#u64 else t1, ?_⟩
                rw [hpc, bind_ok, hpw, bind_ok]; simp only [lift, bind_ok]
                rw [hpr, bind_ok, hcr, bind_ok]
                by_cases hroom : cr < row.incarnation.congestion.mss <;> simp [hroom, ht1]
              · exact ⟨congestion.Repair.Sack, raw, by rw [bind_ok]; rfl⟩
          · exact ⟨row.incarnation.congestion.repair, 0#u64, rfl⟩
        obtain ⟨r1, text, htxt⟩ := htxt
        rw [htxt, bind_ok]; simp only [uncurry_apply_pair]
        obtain ⟨fin, hfin⟩ := fin_goes_total iR iM eR eM { row with incarnation.send := row.incarnation.send, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } } text unsent
        rw [hfin, bind_ok]
        split
        · have hfl : ∃ fl : U8, (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) = ok fl := by
            split <;> exact ⟨_, rfl⟩
          obtain ⟨fl, hfl⟩ := hfl
          rw [hfl, bind_ok]
          cases fin <;> simp [lift]
        · exact htail { row with incarnation.send := row.incarnation.send, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } } in_fast hold rfl rfl rfl rfl
      · exact htail { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } in_fast hold rfl rfl rfl rfl
    cases row.incarnation.congestion.recovery <;> (rw [bind_ok]; simp only [uncurry_apply_pair]; exact hrec _ _)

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

theorem plan_ecn_hold_zero_not_held (row : conn.Conn B E)
    (run : output.Conn.plan_ecn_hold iR iM eR eM row 0#u64 = ok output.Planned.Held) : False := by
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at run
  obtain ⟨mss, _, run⟩ := bind_ok_inv run
  obtain ⟨room, _, run⟩ := bind_ok_inv run
  obtain ⟨retransmitRoom, _, run⟩ := bind_ok_inv run
  have falseZero : ¬ ((0#u64 : U64) > 0#u64) := by decide
  simp only [falseZero, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at run
  obtain ⟨fin, _, run⟩ := bind_ok_inv run
  split at run
  · simp only [lift, bind_ok] at run
    cases ok_inj run
  · exact zero_output_tail_not_held iR iM eR eM row run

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
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨mss, _, h⟩ := bind_ok_inv h
  obtain ⟨tsr, _, h⟩ := bind_ok_inv h
  obtain ⟨rr, _, h⟩ := bind_ok_inv h
  have htail : (do
      let b ← output.Conn.fin_goes iR iM eR eM row 0#u64 u
      if finSent row && b then
        let i ← lift (arrive.ACK ||| arrive.FIN)
        ok (output.Planned.Segment { seq := row.incarnation.send.next, text := 0#u64, flags := i })
      else
        let b2 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
        if (b2 && (row.incarnation.send.max = row.incarnation.send.una)) && (¬ row.incarnation.ack_owed) then
          let i ← row.incarnation.send.next - 1#u64
          ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
        else
          let o ← output.Conn.plan_ack iR iM eR eM row
          match o with
          | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
          | some p => ok (output.Planned.Segment p)) = ok p →
      ∃ pl, p = output.Planned.Segment pl := by
    intro ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    split at ht
    · simp only [lift, bind_ok] at ht; obtain rfl := ok_inj ht; exact ⟨_, rfl⟩
    · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain rfl := ok_inj ht; exact ⟨_, rfl⟩
      · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
        obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM row
        rw [ho] at ho'; obtain rfl := ok_inj ho'
        obtain ⟨p', hp'⟩ := hsome ha h1 h2 h3
        rw [hp'] at ht
        obtain rfl := ok_inj ht; exact ⟨_, rfl⟩
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := ok_inj h; exact ⟨_, rfl⟩
      · obtain rfl := ok_inj h; exact ⟨_, rfl⟩
    · exact htail h
  · exact htail h

theorem plan_new_tx_ack_owed (row : conn.Conn B E) (u : U64) (counted : Bool)
    (p : output.Planned)
    (h : output.Conn.plan_new_tx iR iM eR eM row u counted = ok p)
    (ha : row.incarnation.ack_owed = true)
    (h1 : row.incarnation.state ≠ .Closed) (h2 : row.incarnation.state ≠ .Listen) (h3 : row.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact plan_ecn_hold_ack_owed iR iM eR eM row u p h ha h1 h2 h3
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨tsr, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have htail : ∀ (hold : Bool) (r0 : conn.Conn B E),
        r0.incarnation.ack_owed = true → r0.incarnation.state ≠ .Closed → r0.incarnation.state ≠ .Listen → r0.incarnation.state ≠ .SynSent →
        (do
          let b ← seq.reached row.incarnation.timers.persist row.now
          if (((((¬ (in_fast && hold)) && b) && (r0.incarnation.send.max = r0.incarnation.send.una)) && (u > 0#u64)) && (mss >
            0#u64)) && (tsr > 0#u64) then
            let i ← output.Conn.fits iR iM eR eM r0 u mss
            let fits ← seq.min64 i tsr
            let i1 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64 then
              ok (output.Planned.Segment { seq := r0.incarnation.send.next, text := fits, flags := i1 })
            else
              ok (output.Planned.Segment { seq := r0.incarnation.send.next, text := 1#u64, flags := i1 })
          else
            let b1 ← match row.incarnation.keep_alive_owed with | conn.KeepAlive.No => ok false | conn.KeepAlive.Owed => ok true
            if (b1 && (r0.incarnation.send.max = r0.incarnation.send.una)) && (¬ r0.incarnation.ack_owed) then
              let i ← r0.incarnation.send.next - 1#u64
              ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
            else
              let o ← output.Conn.plan_ack iR iM eR eM r0
              match o with
              | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)) = ok p →
        ∃ pl, p = output.Planned.Segment pl := by
      intro hold r0 ha0 h10 h20 h30 ht
      obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        simp only [lift, bind_ok] at ht
        split at ht <;> (obtain rfl := ok_inj ht; exact ⟨_, rfl⟩)
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
        split at ht
        · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain rfl := ok_inj ht; exact ⟨_, rfl⟩
        · obtain ⟨o, ho, ht⟩ := bind_ok_inv ht
          obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM r0
          rw [ho] at ho'; obtain rfl := ok_inj ho'
          obtain ⟨p', hp'⟩ := hsome ha0 h10 h20 h30
          rw [hp'] at ht
          obtain rfl := ok_inj ht; exact ⟨_, rfl⟩
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨fin, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · simp only [lift, bind_ok] at h; obtain rfl := ok_inj h; exact ⟨_, rfl⟩
        · obtain rfl := ok_inj h; exact ⟨_, rfl⟩
      · exact htail hold { row with incarnation.send := s, incarnation.congestion := { row.incarnation.congestion with recovery := r, repair := r1 } } ha h1 h2 h3 h
    · exact htail hold { row with incarnation.congestion := { row.incarnation.congestion with recovery := r } } ha h1 h2 h3 h

end AckNotNothing

/-- When `row` is in an open state (`Established`..`LastAck`) and `unsent > 0`,
`output.Conn.plan` NEVER returns `Planned.Nothing` (it returns `Segment` or `Held`). -/
theorem plan_ne_nothing_of_unsent_pos {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (u : U64)
    (hst : row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2 ∨
      row.incarnation.state = .CloseWait ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck)
    (hu : conn.Conn.unsent iR iM eR eM row = ok u) (hu_pos : 0 < u.val)
    (hplan : output.Conn.plan iR iM eR eM row = ok output.Planned.Nothing) :
    False := by
  have hu_ne : u ≠ 0#u64 := by intro h0; rw [h0] at hu_pos; exact Nat.lt_irrefl 0 hu_pos
  have hu_gt : u > 0#u64 := hu_pos
  have hnew_ne : ∀ (c1 : conn.Conn B E),
      conn.Conn.unsent iR iM eR eM c1 = ok u →
      output.Conn.plan_new iR iM eR eM c1 = ok output.Planned.Nothing → False := by
    intro c1 hu1 h
    have text_ne : ∀ (c2 : conn.Conn B E) (text : U64),
        output.Conn.plan_new_text iR iM eR eM c2 u text = ok output.Planned.Nothing → False := by
      intro c2 text h
      unfold output.Conn.plan_new_text at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          cases ok_inj h
        · cases ok_inj h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h <;> simp only [lift, bind_ok] at h <;> cases ok_inj h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
          · obtain ⟨o, _, h⟩ := bind_ok_inv h
            cases o with
            | some _ => cases ok_inj h
            | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
    have tx_ne : ∀ (c2 : conn.Conn B E) (counted : Bool),
        output.Conn.plan_new_tx iR iM eR eM c2 u counted = ok output.Planned.Nothing → False := by
      intro c2 counted h
      unfold output.Conn.plan_new_tx at h
      by_cases hth : c2.incarnation.ecn.timer_hold = true
      · rw [ite_eq_left hth, TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
        obtain ⟨m, _, h⟩ := bind_ok_inv h
        obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; simp only [lift, bind_ok] at h
            split at h <;> cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · simp only [lift, bind_ok] at h; cases ok_inj h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h
              split at h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
              · obtain ⟨o, _, h⟩ := bind_ok_inv h
                cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · simp only [lift, bind_ok] at h; cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
            · obtain ⟨o, _, h⟩ := bind_ok_inv h
              cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
      · rw [ite_eq_right hth] at h
        obtain ⟨m, _, h⟩ := bind_ok_inv h
        obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨r, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨hold, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨⟨s, r1, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h <;> (try simp only [lift, bind_ok] at h) <;> cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
              simp only [lift, bind_ok] at h; split at h <;> cases ok_inj h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h
              split at h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
              · obtain ⟨o, _, h⟩ := bind_ok_inv h
                cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
            simp only [lift, bind_ok] at h; split at h <;> cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
            · obtain ⟨o, _, h⟩ := bind_ok_inv h
              cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
    have cold_ne : output.Conn.plan_new_cold iR iM eR eM c1 u = ok output.Planned.Nothing → False := by
      intro h
      unfold output.Conn.plan_new_cold at h
      obtain ⟨limited, -, h⟩ := bind_ok_inv h
      cases limited with
      | some _ => cases ok_inj h
      | none =>
        simp only [lift, bind_ok] at h
        split at h
        · unfold output.Conn.plan_new_initial at h
          simp only [lift, bind_ok] at h
          split at h
          · exact tx_ne c1 true h
          · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            exact text_ne { c1 with incarnation.agreed := a } text h
        · exact tx_ne c1 false h
    unfold output.Conn.plan_new at h
    rw [hu1, bind_ok] at h
    simp only [hu_ne, ↓reduceIte, lift, bind_ok] at h
    split at h
    · exact cold_ne h
    · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      exact text_ne { c1 with incarnation.agreed := a } text h
  have opened : TcpEffect.Opened row.incarnation.state := by
    rcases hst with h | h | h | h | h | h <;> simp [TcpEffect.Opened, h]
  rw [TcpEffect.plan_of_opened _ _ _ _ opened] at hplan
  cases (TcpEffect.plan_open_effect iR iM eR eM row _).mp hplan with
  | syn hni ho hopen =>
    rw [TcpEffect.plan_syn_at_iss _ _ _ _ _ hni] at ho
    obtain rfl := ok_inj ho
    rw [TcpEffect.segment_or_nothing_eq] at hopen; cases ok_inj hopen
  | fresh _ _ hopen => exact hnew_ne row hu hopen
  | owed _ _ hopen =>
    unfold output.Conn.plan_owed at hopen
    obtain ⟨o, _, hopen⟩ := bind_ok_inv hopen
    cases o with
    | none => exact hnew_ne row hu hopen
    | some _ =>
      obtain ⟨_, _, hopen⟩ := bind_ok_inv hopen
      split at hopen
      · obtain ⟨ack, _, hopen⟩ := bind_ok_inv hopen
        cases ack <;> cases ok_inj hopen
      · cases ok_inj hopen

#print axioms plan_ne_nothing_of_unsent_pos

end TcpLayerTopTimersPlan
