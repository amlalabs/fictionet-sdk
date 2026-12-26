import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Lemmas.Timers.RowUnsent.Sent.SentStep3Total
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Lemmas.Flight.Repair
import TcpLayer.Lemmas.Flight.Retransmit
import TcpLayer.Lemmas.Flight.RetryFields
import TcpLayer.Lemmas.Flight.FinHistory

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersEmitRow (PreparedPlanRuns)
open TcpLayerTopFrame
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (rowAtClock_result_same write_chosen_row_spec)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built prepare_some_spec)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

section WriteSentEmitTotal

/-- Flight well formedness and the repair work consumed by a committed send. -/
structure SentFlightPost {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (bR : core.convert.AsRef B (Slice U8))
    (bM : core.convert.AsMut B (Slice U8)) (before after : conn.Conn B E) (plan : output.Plan) : Prop where
  /-- A segment's text is stored in the table at its sequence numbers, so the
  table keeps every group past ISS when the text goes after our SYN is
  acknowledged. -/
  wf : (0 < plan.text.val → before.send.iss.val < before.send.una.val) →
    FlightWf lw after.flight after.send.iss.val after.send.una.val after.send.max.val
      (textStart after + after.send_buffer.len.val)
  beforeSyn : EmptyFlightBeforeSyn before → EmptyFlightBeforeSyn after
  repairShrinks : before.incarnation.resend = .No →
    output.Conn.plan_path_retry bR bM eR eM before = ok (some plan) →
    TcpLayerFlight.flightRetryWork after.flight < TcpLayerFlight.flightRetryWork before.flight

/-- Totality and `SentCorePreserved` of `output.Conn.sent` on a prepared row, with
the table well formed against any bound `issBound` below its groups and below
the start of the segment's text. -/
theorem sent_total_and_core_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (now : U64)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hcms : ColdMaskSound c)
    (hsack : TcpLayerSackInv.SackBoardInv lwE c)
    (hspan_max : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hspan_txt : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hrx_edge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hrx_nxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (issBound : Nat)
    (hflight : TcpLayerTopInv.FlightWf lwE c.flight issBound
      c.incarnation.send.una.val c.incarnation.send.max.val (textStart c + c.send_buffer.len.val))
    (hpast : 0 < b.plan.text.val → issBound < b.plan.seq.val)
    (hsend_end : textStart c + c.send_buffer.len.val < seq.LIMIT.val) :
    ∃ c1 : conn.Conn B E,
      output.Conn.sent bR bM eR eM c b now = ok c1 ∧
      SentCorePreserved c c1 ∧
      FlightWf lwE c1.flight issBound c1.send.una.val c1.send.max.val
        (textStart c1 + c1.send_buffer.len.val) ∧
      (EmptyFlightBeforeSyn c → EmptyFlightBeforeSyn c1) ∧
      (c.incarnation.resend = .No →
        output.Conn.plan_path_retry bR bM eR eM c = ok (some b.plan) →
        TcpLayerFlight.flightRetryWork c1.flight < TcpLayerFlight.flightRetryWork c.flight) := by
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hu64_max : UScalar.max .U64 = 18446744073709551615 := by rw [UScalar.max_def]; decide
  obtain ⟨_, htot_le, hmax_le, _, _⟩ :=
    build_header_and_len bR bM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  have htxt65 : b.plan.text.val ≤ 65535 := by
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan_txt hp).1
        have h2 := (hspan_txt hp).2.1
        have h3 := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have next_lt : c.incarnation.recv.next.val < seq.LIMIT.val - 1 :=
    Nat.lt_of_le_of_lt hrx_nxt_le hrx_edge_lt
  have hseq_le : b.plan.seq.val ≤ c.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have hmax_lt : c.incarnation.send.max.val < seq.LIMIT.val := ready.max_lt
  have huna_ts : c.incarnation.send.una.val ≤ textStart c := Nat.le_max_left _ _
  -- Stage 0: `SentRepairRun`
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := b.plan.seq) (y := b.plan.text) (by omega))
  have hstep0 : ∃ f0 : flight.Flight E,
      TcpEffect.SentRepairRun eR eM c b.plan f0 ∧
      TcpLayerTopInv.FlightWf lwE f0 issBound
        c.incarnation.send.una.val c.incarnation.send.max.val (textStart c + c.send_buffer.len.val) := by
    by_cases hretx : b.plan.seq < c.incarnation.send.max ∧ b.plan.text > 0#u64
    · rcases hretx with ⟨hlt, hpos⟩
      have hposv : 0 < b.plan.text.val := hpos
      have hltv : b.plan.seq.val < c.incarnation.send.max.val := hlt
      cases hcond : TcpEffect.sentRepairCond c b.plan with
      | true =>
        obtain ⟨f0, hrep, hwf0, _⟩ := TcpLayerFlight.flight_repaired_total hflight hmax_lt
          c.incarnation.send.una b.plan.seq i3 c.incarnation.agreed.send_mss (by omega) (by omega)
        exact ⟨f0, .repaired hcond hi3 hrep, hwf0⟩
      | false =>
        let retxEnd := TcpEffect.lesser i3 c.incarnation.send.max
        have hmin : seq.min64 i3 c.incarnation.send.max = ok retxEnd := TcpEffect.min64_eq _ _
        have hminv : retxEnd.val = min i3.val c.incarnation.send.max.val := TcpEffect.lesser_val _ _
        have htxt_le : i3.val ≤ textStart c + c.send_buffer.len.val := by
          have := (hspan_txt hposv).2.1; omega
        obtain ⟨f0, hret, hwf0, _⟩ := TcpLayerFlight.flight_retransmitted_total hflight hmax_lt
          b.plan.seq retxEnd c.incarnation.send.una (by omega) (by omega) (by omega) (by omega)
          (hpast hposv)
        exact ⟨f0, .retransmitted hlt hpos hcond hi3 hmin hret, hwf0⟩
    · exact ⟨c.flight, .skip hretx, hflight⟩
  obtain ⟨f0, hrep_run, hwf0⟩ := hstep0
  let c0 : conn.Conn B E := { c with flight := f0, incarnation.wait_v6 := 0#u128 }
  -- Stage 1: `SentResendRun`
  have hstep1 : ∃ self1 : conn.Conn B E,
      TcpEffect.SentResendRun bR bM eR eM c0 b.plan self1 ∧
      SentCorePreserved c self1 ∧ ColdMaskSound self1 ∧
      self1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self1.incarnation.recv = c.incarnation.recv ∧
      self1.incarnation.send = c.incarnation.send ∧
      self1.flight = f0 := by
    have hres_tot : ∃ r0, output.Conn.resent bR bM eR eM c0
          b.plan.seq b.plan.text c0.incarnation.send.max = ok r0 ∧
        SentCorePreserved c r0 ∧ ColdMaskSound r0 ∧
        r0.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        r0.incarnation.recv = c.incarnation.recv ∧
        r0.incarnation.send = c.incarnation.send ∧
        r0.flight = f0 := by
      obtain ⟨r0, hr0, h1, h2⟩ := TcpLayerTopTimersEmitSent.resent_spec bR bM eR eM c0
        b.plan.seq b.plan.text c0.incarnation.send.max
        (fun _ _ => by
          have hm : c.incarnation.send.max.val < seq.LIMIT.val := hmax_lt
          simp [U64.max, U64.numBits] at *
          omega)
      refine ⟨r0, hr0, ?_⟩
      by_cases hsk : c.incarnation.send.max.val ≤ b.plan.seq.val ∨ b.plan.text = 0#u64
      · rw [h1 hsk]; exact ⟨by sent_core_rfl, hcms, rfl, rfl, rfl, rfl⟩
      · have hnsk : b.plan.seq.val < c.incarnation.send.max.val ∧ b.plan.text ≠ 0#u64 :=
          ⟨by omega, fun he => hsk (Or.inr he)⟩
        obtain ⟨_, _, _, _, hrf, hrnf⟩ := h2 hnsk
        by_cases hrf_c : c.incarnation.resend = .First
        · rw [hrf hrf_c]; exact ⟨by sent_core_rfl, hcms, rfl, rfl, rfl, rfl⟩
        · rw [hrnf hrf_c]; exact ⟨by sent_core_rfl, hcms, rfl, rfl, rfl, rfl⟩
    by_cases hno : c0.incarnation.resend = .No
    · exact ⟨c0, .no_resend hno, by sent_core_rfl, hcms, rfl, rfl, rfl, rfl⟩
    · by_cases htxt : b.plan.text > 0#u64
      · obtain ⟨r0, hr0, hp⟩ := hres_tot
        exact ⟨r0, .resent_text hno htxt hr0, hp⟩
      · obtain ⟨w, hw⟩ := resend_waits_total bR bM eR eM lwE c0 b.plan hsack hmss ready.una_max hmax_lt hspan_max
        cases w with
        | true => exact ⟨c0, .waits hno htxt hw, by sent_core_rfl, hcms, rfl, rfl, rfl, rfl⟩
        | false =>
          obtain ⟨r0, hr0, hp⟩ := hres_tot
          exact ⟨r0, .resent_empty hno htxt hw hr0, hp⟩
  obtain ⟨self1, hres_run, hp1, hcms1, hmss1, hrecv1, hsend1, hflt1⟩ := hstep1
  -- Stage 2: `SentIdleRun`
  have hs2_ex : ∃ (idle : Bool) (self2 : conn.Conn B E),
      TcpEffect.SentIdleRun bR bM eR eM self1 b.plan now idle self2 ∧
      SentCorePreserved c self2 ∧ ColdMaskSound self2 ∧
      self2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self2.incarnation.recv = c.incarnation.recv ∧
      self2.incarnation.send = c.incarnation.send ∧
      self2.flight = f0 := by
    have hidle_ex : ∃ idle : Bool, alive.Conn.idle_on bR bM eR eM self1 = ok idle :=
      ⟨TcpLayerIdleOn.idleOn self1, TcpLayerIdleOn.idle_on_eq bR bM eR eM self1⟩
    obtain ⟨idle, hidle_on⟩ := hidle_ex
    cases idle with
    | false => exact ⟨false, self1, .off hidle_on, hp1, hcms1, hmss1, hrecv1, hsend1, hflt1⟩
    | true =>
      have his := TcpEffect.idle_sent_eq bR bM eR eM self1 b.plan now
      exact ⟨true, _, .on hidle_on his, hp1.trans (by sent_core_rfl),
        ⟨fun h => hcms1.1 h, fun h => hcms1.2 h⟩, hmss1, hrecv1, hsend1, hflt1⟩
  obtain ⟨idle, self2, hidle_run, hp2, hcms2, hmss2, hrecv2, hsend2, hflt2⟩ := hs2_ex
  let flightWellFormed (f : flight.Flight E) : Prop :=
    TcpLayerTopInv.FlightWf lwE f issBound c.incarnation.send.una.val
      c.incarnation.send.max.val (textStart c + c.send_buffer.len.val)
  have beforeFin : flightWellFormed self2.flight := by
    unfold flightWellFormed
    rw [hflt2]
    exact hwf0
  -- Stage 3: `SentEndRun`
  have hs3_ex : ∃ (self3 : conn.Conn B E) (end1 : U64),
      TcpEffect.SentEndRun bR bM eR eM self2 b.plan b.header
        (TcpEffect.sentRepairsFin c b.plan) self3 i3 end1 ∧
      SentCorePreserved c self3 ∧ ColdMaskSound self3 ∧
      self3.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self3.incarnation.recv = c.incarnation.recv ∧
      self3.incarnation.send.una = c.incarnation.send.una ∧
      self3.incarnation.send.max = c.incarnation.send.max ∧
      flightWellFormed self3.flight := by
    by_cases hsf : TcpEffect.sentSynFin b.plan = 0#u8
    · exact ⟨self2, i3, .plain hsf hi3, hp2, hcms2, hmss2, hrecv2,
        congrArg conn.Sending.una hsend2, congrArg conn.Sending.max hsend2, beforeFin⟩
    · have hsyn_le : (TcpEffect.sentHasSyn b.plan).val ≤ 1 := by
        unfold TcpEffect.sentHasSyn
        cases ((TcpEffect.sentSynFin b.plan &&& arrive.SYN) != 0#u8) <;> decide
      have hfin_le : (TcpEffect.sentHasFin b.plan).val ≤ 1 := by
        unfold TcpEffect.sentHasFin
        cases ((TcpEffect.sentSynFin b.plan &&& arrive.FIN) != 0#u8) <;> decide
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec
        (UScalar.add_spec (x := i3) (y := TcpEffect.sentHasSyn b.plan) (by omega))
      obtain ⟨end1, hend1, _⟩ := ok_of_spec
        (UScalar.add_spec (x := i4) (y := TcpEffect.sentHasFin b.plan) (by omega))
      by_cases hfin : TcpEffect.sentHasFin b.plan = 0#u64
      · exact ⟨self2, end1, .syn_only hsf hfin hi3 hi4 hend1, hp2, hcms2, hmss2, hrecv2,
          congrArg conn.Sending.una hsend2, congrArg conn.Sending.max hsend2, beforeFin⟩
      · have headerVal := Library.cast_usize_u64_val b.header
        obtain ⟨packetLen, packetLenOk, _⟩ := Library.add_ok b.plan.text
          (UScalar.cast .U64 b.header) (by omega)
        obtain ⟨recorded, recordOk, historyWf⟩ := TcpLayerFlight.flight_record_fin_total
          packetLen (TcpEffect.sentRepairsFin c b.plan) beforeFin
        have haf := TcpLayerTopTimersEmitSent.after_fin_sent_spec bR bM eR eM
          { self2 with incarnation.send.fin := .Sent i3, flight := recorded }
        have unaKept : self2.incarnation.send.una = c.incarnation.send.una := congrArg conn.Sending.una hsend2
        have maxKept : self2.incarnation.send.max = c.incarnation.send.max := congrArg conn.Sending.max hsend2
        refine ⟨_, end1, .with_fin hsf hfin hi3 packetLenOk recordOk haf hi4 hend1,
          ?_, ?_, hmss2, hrecv2, unaKept, maxKept, historyWf⟩
        · refine hp2.trans { SentCorePreserved.refl self2 with state_step := ?_, reopen_prev_max_eq := ?_, fresh_back := ?_ }
          · cases self2.incarnation.state <;> simp
          · cases self2.incarnation.state <;> rfl
          · intro hs
            revert hs
            cases self2.incarnation.state <;> simp
        · constructor
          · intro hct; apply hcms2.1
            unfold coldTx conn.Conn.state at hct ⊢
            dsimp only at hct ⊢
            cases hst : self2.incarnation.state <;> simp only [hst] at hct ⊢ <;> exact hct
          · intro hcr; apply hcms2.2
            cases htw : self2.reopen.from_tw
            · unfold coldRx at hcr ⊢
              dsimp only at hcr ⊢
              cases hst : self2.incarnation.state <;>
                simp only [hst, htw, Bool.false_eq_true, ↓reduceIte] at hcr ⊢ <;> exact hcr
            · unfold coldRx; simp [htw]
  obtain ⟨self3, end1, hend_run, hp3, hcms3, hmss3, hrecv3, huna3, hmax3, hflt3⟩ := hs3_ex
  -- Stage 4: `SentKarnRun`
  have hs4_ex : ∃ self4 : conn.Conn B E,
      TcpEffect.SentKarnRun bR bM eR eM self3 b.plan end1 c.incarnation.send.max now self4 ∧
      SentCorePreserved c self4 ∧ ColdMaskSound self4 ∧
      self4.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self4.incarnation.recv = c.incarnation.recv ∧
      self4.incarnation.send.una = c.incarnation.send.una ∧
      self4.incarnation.send.max = c.incarnation.send.max ∧
      flightWellFormed self4.flight := by
    by_cases hadv : end1 = b.plan.seq
    · exact ⟨self3, .skip hadv, hp3, hcms3, hmss3, hrecv3, huna3, hmax3, hflt3⟩
    · have hk_ex : ∃ self4,
          output.Conn.sent_karn bR bM eR eM self3 b.plan.seq end1 c.incarnation.send.max now = ok self4 ∧
          SentCorePreserved c self4 ∧ ColdMaskSound self4 ∧
          self4.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
          self4.incarnation.recv = c.incarnation.recv ∧
          self4.incarnation.send.una = c.incarnation.send.una ∧
          self4.incarnation.send.max = c.incarnation.send.max ∧
          flightWellFormed self4.flight := by
        rw [TcpLayerTopTimersEmitSent.sent_karn_spec]
        refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · split <;> [exact hp3.trans (by sent_core_rfl); (split <;> exact hp3.trans (by sent_core_rfl))]
        · split <;> [exact hcms3; (split <;> exact hcms3)]
        · split <;> [exact hmss3; (split <;> exact hmss3)]
        · split <;> [exact hrecv3; (split <;> exact hrecv3)]
        · split <;> [exact huna3; (split <;> exact huna3)]
        · split <;> [exact hmax3; (split <;> exact hmax3)]
        · split <;> [exact hflt3; (split <;> exact hflt3)]
      obtain ⟨self4, hk, hp4, hcms4, hmss4, hrecv4, huna4, hmax4, hflt4⟩ := hk_ex
      exact ⟨self4, .karn hadv hk, hp4, hcms4, hmss4, hrecv4, huna4, hmax4, hflt4⟩
  obtain ⟨self4, hkarn_run, hp4, hcms4, _, hrecv4, huna4, hmax4, hflt4⟩ := hs4_ex
  let maxAfter := TcpEffect.sentMaxSeq self4 end1
  have dataBeforeEnd : i3.val ≤ end1.val := by
    match hend_run with
    | .plain .. => exact Nat.le_refl _
    | .syn_only (syn_end_ok := addedSyn) (end_ok := addedFin) .. =>
      have syn := Library.add_val addedSyn
      have fin := Library.add_val addedFin
      omega
    | .with_fin (syn_end_ok := addedSyn) (end_ok := addedFin) .. =>
      have syn := Library.add_val addedSyn
      have fin := Library.add_val addedFin
      omega
  have maxAfterBounds : c.send.max.val ≤ maxAfter.val ∧ end1.val ≤ maxAfter.val := by
    unfold maxAfter TcpEffect.sentMaxSeq
    split
    · rename_i advances
      have before : c.send.max.val < end1.val := hmax4 ▸ advances
      exact ⟨before.le, Nat.le_refl _⟩
    · rename_i kept
      rw [hmax4]
      have above : end1.val ≤ c.send.max.val := hmax4 ▸ le_of_not_gt kept
      exact ⟨Nat.le_refl _, above⟩
  obtain ⟨maxBefore, endBefore⟩ := maxAfterBounds
  have newMaxLe : max c.send.max.val i3.val ≤ maxAfter.val :=
    max_le maxBefore (dataBeforeEnd.trans endBefore)

  -- Stage 5a: `SentFlightRecordRun`
  have hs5f_ex : ∃ f1 : flight.Flight E,
      TcpEffect.SentFlightRecordRun eR eM c self4 b.plan i3 end1 f1 ∧
      FlightWf lwE f1 issBound c.send.una.val
        (max c.send.max.val i3.val) (textStart c + c.send_buffer.len.val) := by
    have hwf4 : FlightWf lwE self4.flight issBound c.send.una.val c.send.max.val
        (textStart c + c.send_buffer.len.val) := hflt4
    have keepFlight : FlightWf lwE self4.flight issBound c.send.una.val
        (max c.send.max.val i3.val) (textStart c + c.send_buffer.len.val) :=
      hwf4.mono (Nat.le_max_left _ _) (Nat.le_refl _) id
    by_cases hadv : end1 > self4.incarnation.send.max
    · by_cases hbig : b.plan.text > 16#u64
      · have htxt_pos : 0 < b.plan.text.val := by
          have : 16 < b.plan.text.val := hbig; omega
        have hi3_text : i3.val ≤ textStart c + c.send_buffer.len.val := by
          have := (hspan_txt htxt_pos).2.1; omega
        let newMax := max c.send.max.val i3.val
        have newMaxInRange : newMax < seq.LIMIT.val :=
          max_lt hmax_lt (hi3_text.trans_lt hsend_end)
        have room : newMax - c.incarnation.send.una.val ≤ 2147483647 := by
          change max c.incarnation.send.max.val i3.val - c.incarnation.send.una.val ≤ 2147483647
          omega
        by_cases hfresh : b.plan.seq ≥ c.incarnation.send.max
        · have hafter : ∀ i, i < self4.flight.len.val →
              (TcpLayerTopInv.flightGroupAt lwE self4.flight i).2.1 ≤ b.plan.seq.val := by
            intro i hi
            obtain ⟨_, _, _, _, groupEnd, _⟩ := hwf4.groups_wf i hi
            exact groupEnd.trans hfresh
          have hpwf : TcpLayerTopInv.PacketGroupWf (b.plan.seq.val, i3.val, b.plan.text.val)
              newMax (textStart c + c.send_buffer.len.val) := by
            dsimp [PacketGroupWf]
            exact ⟨htxt_pos, by omega, by omega, ⟨1, by omega⟩, Nat.le_max_right _ _, hi3_text⟩
          obtain ⟨f1, hrec, recorded, _⟩ := TcpLayerFlight.flight_record_packet_total keepFlight newMaxInRange
            b.plan.seq i3 self4.incarnation.send.una b.plan.text (by rw [huna4]; exact room) hpwf hafter
            (hpast htxt_pos)
          exact ⟨f1, .record_packet hadv hbig hfresh hrec, recorded⟩
        · obtain ⟨f1, hrec, recorded, _⟩ := TcpLayerFlight.flight_record_total hwf4 (Nat.le_max_left _ _)
            (Nat.le_refl _) newMaxInRange c.incarnation.send.max i3 self4.incarnation.send.una
            (by rw [huna4]; exact room) (Nat.le_refl _) (Nat.le_max_right _ _) hi3_text (by omega)
            (by
              have past := hpast htxt_pos
              have below : ¬ c.incarnation.send.max.val ≤ b.plan.seq.val := hfresh
              omega)
          exact ⟨f1, .record_overlap hadv hbig hfresh hrec, recorded⟩
      · exact ⟨self4.flight, .small_text hadv hbig, keepFlight⟩
    · exact ⟨self4.flight, .no_advance hadv, keepFlight⟩
  obtain ⟨f1, hrec_run, flightRecorded⟩ := hs5f_ex
  -- ACK and send cursor updates
  have hs5_ex : ∃ (self5 : conn.Conn B E) (tc0 : Bool),
      TcpEffect.SentAckRun bR bM eR eM self4 b.plan b.window end1 c.incarnation.send.max f1 idle self5 tc0 ∧
      SentCorePreserved c self5 ∧ ColdMaskSound self5 ∧
      self5.flight = f1 ∧ self5.send.max = maxAfter := by
    by_cases haf : (b.plan.flags &&& arrive.ACK) = 0#u8
    · exact ⟨_, idle, .no_ack haf, hp4.trans (by sent_core_rfl), hcms4, rfl, rfl⟩
    · by_cases hsf : (TcpEffect.sentSynFin b.plan &&& arrive.SYN) = 0#u8
      · obtain ⟨_, hof, _⟩ := TcpLayerTopTimersEmitSent.offered_spec bR bM eR eM
          (TcpEffect.sentPreOffered self4 b.plan end1 f1) b.window
          (by change self4.incarnation.agreed.receive_shift.val ≤ 14; rw [hp4.agreed_eq]; exact hrx_sh)
          (by change self4.incarnation.recv.next.val < seq.LIMIT.val - 1; rw [hrecv4]; exact next_lt)
        exact ⟨_, TcpEffect.sentAckTimerChanged self4 idle, .ack haf hsf hof,
          (hp4.trans (by sent_core_rfl)).trans (by sent_core_rfl), hcms4, rfl, rfl⟩
      · obtain ⟨_, how, _⟩ := TcpLayerTopTimersEmitSent.offered_syn_spec bR bM eR eM
          (TcpEffect.sentPreOfferedSyn self4 b.plan end1 c.incarnation.send.max f1) b.window
          (by change self4.incarnation.recv.next.val < seq.LIMIT.val - 1; rw [hrecv4]; exact next_lt)
        exact ⟨_, TcpEffect.sentAckTimerChanged self4 idle, .ack_syn haf hsf how,
          (hp4.trans (by sent_core_rfl)).trans (by sent_core_rfl), hcms4, rfl, rfl⟩
  obtain ⟨self5, tc0, hack_run, hp5, hcms5, flight5, max5⟩ := hs5_ex
  -- Stage 6: `SentRetransRun`
  have hs6_ex : ∃ (self6 : conn.Conn B E) (tc1 : Bool),
      TcpEffect.SentRetransRun bR bM eR eM c self5 b.plan end1 now tc0 self6 tc1 ∧
      SentCorePreserved c self6 ∧ (b.plan.text = 0#u64 → ColdMaskSound self6) ∧
      self6.flight = f1 ∧ self6.send.max = maxAfter := by
    have arm_preserves : ∀ (selfMid : conn.Conn B E) (rto : U64) (timerMid : Bool),
        SentCorePreserved c selfMid → (b.plan.text = 0#u64 → ColdMaskSound selfMid) →
        SentCorePreserved c (TcpEffect.sentArmRow c self5 selfMid b.plan end1 now rto timerMid) ∧
          (b.plan.text = 0#u64 →
            ColdMaskSound (TcpEffect.sentArmRow c self5 selfMid b.plan end1 now rto timerMid)) := by
      intro selfMid rto timerMid hp_mid hcms_mid
      have hneg : (TcpEffect.sentArmFields c self5 selfMid b.plan end1 now rto timerMid).retrans.negative_advice_owed =
          selfMid.incarnation.retrans.negative_advice_owed := by
        unfold TcpEffect.sentArmFields
        dsimp only
        by_cases start : ((end1 != b.plan.seq) &&
            (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
              decide (c.incarnation.send.max = self5.incarnation.send.una))) = true
        · simp only [start, ↓reduceIte]
        · by_cases again : (((end1 != b.plan.seq) && decide (b.plan.seq = self5.incarnation.send.una)) &&
              decide (b.plan.seq < c.incarnation.send.max)) = true
          · by_cases later : core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit <;>
              simp only [start, again, later, Bool.false_eq_true, ↓reduceIte]
          · simp only [start, again, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hp_mid.trans { SentCorePreserved.refl selfMid with neg_advice_eq := hneg }, fun ht0 =>
        TcpLayerTopTimersRowUnsent.sent_arm_preserves_cold_mask c self5 selfMid b.plan end1 now rto timerMid
          (hcms_mid ht0)⟩
    by_cases htxt : b.plan.text > 0#u64
    · have hnot_zero : b.plan.text = 0#u64 → False := fun h0 => by
        have : 0 < b.plan.text.val := htxt
        rw [h0] at this; exact Nat.lt_irrefl 0 this
      obtain ⟨rto, hrto, _⟩ := TcpEffect.rto_ms_exists bR bM eR eM self5
      obtain ⟨i49, hi49, _⟩ := TcpEffect.max64_exists
        self5.incarnation.send_cold.largest_flight_segment b.plan.text
      by_cases hcold : (self5.incarnation.cold_mask &&& TcpEffect.sentColdPayloadMask) = 0#u8
      · have hp_mid : SentCorePreserved c
            (TcpEffect.sentTextRow (TcpEffect.sentWithLargest self5 i49) now) :=
          hp5.trans (by sent_core_rfl)
        exact ⟨_, _, .text_hot htxt hrto hi49 hcold,
          (arm_preserves _ rto _ hp_mid (fun h0 => (hnot_zero h0).elim)).1,
          fun h0 => (hnot_zero h0).elim, flight5, max5⟩
      · have hiss5 : (TcpEffect.sentWithLargest self5 i49).incarnation.send.iss.val < U64.max := by
          change self5.incarnation.send.iss.val < U64.max
          rw [hp5.send_iss_eq]
          have h1 := ready.iss_una; have h2 := ready.una_max; have h3 := ready.max_lt
          unfold conn.Conn.send at h1 h2 h3
          rw [hlim_val] at h3
          rw [U64.max_eq]
          omega
        obtain ⟨sc0, hsc0, hp_sc0, _, flightCold, maxCold⟩ := sent_cold_core bR bM eR eM
          (TcpEffect.sentWithLargest self5 i49) b.plan c.incarnation.send.max end1 now hiss5 hcms5
        have hp_mid : SentCorePreserved c (TcpEffect.sentTextRow sc0 now) :=
          ((hp5.trans (by sent_core_rfl)).trans hp_sc0).trans (by sent_core_rfl)
        exact ⟨_, _, .text_cold htxt hrto hi49 hcold hsc0,
          (arm_preserves _ rto _ hp_mid (fun h0 => (hnot_zero h0).elim)).1,
          fun h0 => (hnot_zero h0).elim, flightCold.trans flight5, maxCold.trans max5⟩
    · cases hneed : TcpEffect.sentNeedsRetrans c self5 b.plan end1 with
      | false => exact ⟨self5, tc0, .skip hneed, hp5, fun _ => hcms5, flight5, max5⟩
      | true =>
        obtain ⟨rto, hrto, _⟩ := TcpEffect.rto_ms_exists bR bM eR eM self5
        obtain ⟨hp6, hcms6⟩ := arm_preserves self5 rto tc0 hp5 (fun _ => hcms5)
        exact ⟨_, _, .empty hneed htxt hrto, hp6, hcms6, flight5, max5⟩
  obtain ⟨self6, tc1, hretrans_run, hp6, hcms6, flight6, max6⟩ := hs6_ex
  -- Stage 7: `SentSynFinColdRun`
  have hs7_ex : ∃ self7 : conn.Conn B E,
      TcpEffect.SentSynFinColdRun bR bM eR eM self6 b.plan c.incarnation.send.max end1 now self7 ∧
      SentCorePreserved c self7 ∧ self7.flight = f1 ∧ self7.send.max = maxAfter := by
    by_cases hsf : TcpEffect.sentSynFin b.plan = 0#u8
    · exact ⟨self6, .skip (Or.inl hsf), hp6, flight6, max6⟩
    · by_cases htxt0 : b.plan.text = 0#u64
      · by_cases hctx : (self6.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
        · exact ⟨self6, .skip (Or.inr (Or.inr hctx)), hp6, flight6, max6⟩
        · have hiss6 : self6.incarnation.send.iss.val < U64.max := by
            rw [hp6.send_iss_eq]
            have h1 := ready.iss_una; have h2 := ready.una_max; have h3 := ready.max_lt
            unfold conn.Conn.send at h1 h2 h3
            rw [hlim_val] at h3
            rw [U64.max_eq]
            omega
          obtain ⟨sc0, hsc0, hp_sc0, _, flightCold, maxCold⟩ := sent_cold_core bR bM eR eM self6 b.plan
            c.incarnation.send.max end1 now hiss6 (hcms6 htxt0)
          exact ⟨sc0, .cold hsf htxt0 hctx hsc0, hp6.trans hp_sc0, flightCold.trans flight6, maxCold.trans max6⟩
      · exact ⟨self6, .skip (Or.inr (Or.inl htxt0)), hp6, flight6, max6⟩
  obtain ⟨self7, hsf_cold_run, hp7, flight7, max7⟩ := hs7_ex
  -- Stage 8: `SentTailRun`
  have hs8_ex : ∃ c1 : conn.Conn B E,
      TcpEffect.SentTailRun bR bM eR eM self7 now idle tc1 c1 ∧
      SentCorePreserved c c1 ∧ c1.flight = f1 ∧ c1.send.max = maxAfter := by
    obtain ⟨u, hu, _⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM self7
    have hpers : ∃ persistTimer tc2,
        TcpEffect.SentPersistRun bR bM eR eM self7 u now tc1 persistTimer tc2 := by
      cases hpa : TcpEffect.sentNeedsPersistArm self7 u with
      | false => exact ⟨_, _, .no_arm hpa⟩
      | true =>
        obtain ⟨d, hd, _⟩ := TcpLayerTopTimersEmitRow.persist_ms_spec bR bM eR eM self7
        exact ⟨_, _, .arm hpa hd⟩
    obtain ⟨persistTimer, tc2, hpers_run⟩ := hpers
    let pre7 : conn.Conn B E :=
      { self7 with incarnation := { self7.incarnation with timers := { self7.incarnation.timers with persist := persistTimer } } }
    have hp_pre7 : SentCorePreserved c pre7 := hp7.trans (by sent_core_rfl)
    have harm_ex : ∃ self8 : conn.Conn B E,
        TcpEffect.SentIdleArmRun bR bM eR eM pre7 idle self8 ∧
        SentCorePreserved c self8 ∧ self8.flight = f1 ∧ self8.send.max = maxAfter := by
      cases idle with
      | false => exact ⟨pre7, .off rfl, hp_pre7, flight7, max7⟩
      | true =>
        obtain ⟨_, _, _, _, harm, _⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM pre7
        exact ⟨_, .on rfl harm, hp_pre7.trans (by sent_core_rfl), flight7, max7⟩
    obtain ⟨self8, harm_run, hp8, flight8, max8⟩ := harm_ex
    have hsettle_ex : ∃ self9 : conn.Conn B E,
        TcpEffect.SentSettleRun self8 tc2 self9 ∧ SentCorePreserved c self9 ∧
        self9.flight = f1 ∧ self9.send.max = maxAfter := by
      cases tc2 with
      | false => exact ⟨self8, .unchanged rfl, hp8, flight8, max8⟩
      | true =>
        obtain ⟨_, hsettle, _⟩ := TcpEffect.settle_exists self8.incarnation.timers
        exact ⟨_, .settle rfl hsettle, hp8.trans (by sent_core_rfl), flight8, max8⟩
    obtain ⟨self9, hsettle_run, hp9, flight9, max9⟩ := hsettle_ex
    have hmore_ex : ∃ moreText : Bool, TcpEffect.SentMoreTextRun self9 u moreText := by
      by_cases hpos : u > 0#u64
      · obtain ⟨b9, hb9⟩ := TcpLayerTier1.reached_ok self9.incarnation.timers.persist self9.now
        exact ⟨_, .has_unsent hpos hb9⟩
      · exact ⟨false, .no_unsent hpos⟩
    obtain ⟨moreText, hmore_run⟩ := hmore_ex
    let final := TcpEffect.sentFinalRow self9 moreText
    have hp_fin : SentCorePreserved c final ∧ final.flight = f1 ∧ final.send.max = maxAfter := by
      unfold final TcpEffect.sentFinalRow
      split <;> exact ⟨hp9.trans (by sent_core_rfl), flight9, max9⟩
    exact ⟨TcpEffect.sentFinalRow self9 moreText,
      .mk hu hpers_run harm_run hsettle_run hmore_run, hp_fin⟩
  obtain ⟨c1, htail_run, hp_fin, flightFin, maxFin⟩ := hs8_ex
  have flightFinal : FlightWf lwE c1.flight issBound c1.send.una.val c1.send.max.val
      (textStart c1 + c1.send_buffer.len.val) := by
    have textEq : textStart c1 = textStart c := by
      unfold textStart
      rw [hp_fin.send_iss_eq, hp_fin.send_una_eq]
    rw [flightFin, maxFin, textEq, hp_fin.send_buffer_eq, hp_fin.send_una_eq]
    exact flightRecorded.mono newMaxLe (Nat.le_refl _) id
  have flightKarn : self4.flight = self3.flight := by
    cases hkarn_run with
    | skip => rfl
    | karn _ applied =>
      have fields := TcpLayerTopTimersBurstSent.sent_karn_fields bR bM eR eM _ _ _ _ _ _ applied
      have kept := congrArg conn.Conn.flight fields
      exact kept
  have endFlight {f : flight.Flight E}
      (run : output.Conn.after_fin_sent bR bM eR eM
        { self2 with incarnation.send.fin := .Sent i3, flight := f } = ok self3) :
      self3.flight = f := by
    obtain ⟨fields, _, _⟩ := TcpLayerTopTimersBurstSent.after_fin_sent_fields bR bM eR eM _ _ run
    exact congrArg conn.Conn.flight fields
  have noDataChange (empty : b.plan.text = 0#u64) : f0 = c.flight := by
    cases hrep_run with
    | repaired cond _ _ => simp [TcpEffect.sentRepairCond, empty] at cond
    | retransmitted _ text _ _ _ _ => rw [empty] at text; cases text
    | skip => rfl
  have beforeSyn : EmptyFlightBeforeSyn c → EmptyFlightBeforeSyn c1 := by
    intro initial unsent
    have finalMax : maxAfter = c.send.iss := maxFin.symm.trans (unsent.trans hp_fin.send_iss_eq)
    have initialMax : c.send.max = c.send.iss := by
      apply UScalar.eq_of_val_eq
      rw [finalMax] at maxBefore
      exact Nat.le_antisymm maxBefore (ready.iss_una.trans ready.una_max)
    have endAtIss : end1.val ≤ c.incarnation.send.iss.val := finalMax ▸ endBefore
    have textZero : b.plan.text = 0#u64 := by
      rcases ready.plan_facts.seq_ge_una_or_ka with starts | ⟨_, empty, _, _, _⟩
      · apply UScalar.eq_of_val_eq
        change b.plan.text.val = 0
        have dataValue := Library.add_val hi3
        omega
      · exact empty
    have afterEnd : self3.flight = self2.flight := by
      cases hend_run with
      | plain => rfl
      | syn_only => rfl
      | with_fin _ finSet addText _ _ _ addSyn addFin =>
        rcases ready.plan_facts.seq_ge_una_or_ka with starts | ⟨_, _, keepFlags, _, _⟩
        · have finLength : 0 < (TcpEffect.sentHasFin b.plan).val := by
            unfold TcpEffect.sentHasFin at finSet ⊢
            generalize ((TcpEffect.sentSynFin b.plan &&& arrive.FIN) != 0#u8) = hasFin at finSet ⊢
            cases hasFin
            · exact (finSet rfl).elim
            · decide
          have dataValue := Library.add_val addText
          have syn := Library.add_val addSyn
          have fin := Library.add_val addFin
          omega
        · have noFin : TcpEffect.sentHasFin b.plan = 0#u64 := by
            unfold TcpEffect.sentHasFin TcpEffect.sentSynFin
            rw [keepFlags, arrive.FIN_eq]
            rfl
          exact (finSet noFin).elim
    have noAdvance : ¬ (end1 > self4.incarnation.send.max) := by
      intro advances
      have traveled : self4.send.max.val < end1.val := advances
      rw [hmax4, initialMax] at traveled
      exact Nat.not_lt_of_ge endAtIss traveled
    have recorded : f1 = self4.flight := by
      cases hrec_run with
      | no_advance => rfl
      | small_text advances _ => exact (noAdvance advances).elim
      | record_packet advances _ _ _ => exact (noAdvance advances).elim
      | record_overlap advances _ _ _ => exact (noAdvance advances).elim
    rw [flightFin, recorded, flightKarn, afterEnd, hflt2, noDataChange textZero]
    exact initial initialMax
  have finalWork : TcpLayerFlight.flightRetryWork c1.flight = TcpLayerFlight.flightRetryWork self3.flight := by
    rw [flightFin, TcpLayerFlight.sent_flight_record_keeps_work hrec_run, flightKarn]
  have repairShrinks (noResend : c.incarnation.resend = .No)
      (chosen : output.Conn.plan_path_retry bR bM eR eM c = ok (some b.plan)) :
      TcpLayerFlight.flightRetryWork c1.flight < TcpLayerFlight.flightRetryWork c.flight := by
    rw [finalWork]
    obtain ⟨atMax, noHold, aboveUna, withinMss, withinWindow, withinMax, payload⟩ :=
      TcpLayerFlight.plan_path_retry_some_pure chosen
    cases payload with
    | data positive _ _ =>
      have byteRepair := TcpLayerFlight.sent_path_retry_consumes_work noResend chosen positive hrep_run
      have kept : TcpLayerFlight.flightRetryWork self3.flight ≤ TcpLayerFlight.flightRetryWork f0 := by
        cases hend_run with
        | plain => rw [hflt2]
        | syn_only => rw [hflt2]
        | with_fin _ _ _ _ recorded finish _ _ =>
          rw [endFlight finish, ← hflt2]
          obtain ⟨kept, _⟩ := TcpLayerFlight.flight_record_fin_retry_work recorded
          exact kept
      exact kept.trans_lt byteRepair
    | fin pending _ _ empty flags _ _ _ =>
      have beforePending : self2.flight.retry_fin = true := by
        rw [hflt2, noDataChange empty]
        exact pending
      have carriesFin : TcpEffect.sentHasFin b.plan ≠ 0#u64 := by
        rw [TcpEffect.sentHasFin, TcpEffect.sentSynFin, flags, arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]
        decide
      have control : TcpEffect.sentSynFin b.plan ≠ 0#u8 := by
        rw [TcpEffect.sentSynFin, flags, arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]
        decide
      cases hend_run with
      | plain noControl _ => exact (control noControl).elim
      | syn_only _ noFin _ _ _ => exact (carriesFin noFin).elim
      | with_fin _ _ _ _ recorded finish _ _ =>
        rw [endFlight finish, ← noDataChange empty, ← hflt2]
        have actualCapacity := TcpLayerFlight.flight_record_fin_capacity_of_storage beforeFin.cap
          (beforeFin.fin_storage (Or.inr beforePending)) recorded
        obtain ⟨_, consumes⟩ := TcpLayerFlight.flight_record_fin_retry_work recorded
        exact consumes actualCapacity beforePending
  exact ⟨c1, (TcpEffect.sent_effect bR bM eR eM c b now c1).mpr
    (.mk hrep_run hres_run hidle_run hend_run hkarn_run hrec_run hack_run hretrans_run hsf_cold_run htail_run),
    hp_fin, flightFinal, beforeSyn, repairShrinks⟩

/-- Combined totality and `SentCorePreserved` of `output.Conn.sent` on a prepared row.
The table is well formed past ISS when the segment's text goes after our SYN is
acknowledged; without that the run is total against the bound 0, below ISS
(`hiss_min`). -/
theorem sent_total_and_core {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (now : U64)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hcms : ColdMaskSound c)
    (hsack : TcpLayerSackInv.SackBoardInv lwE c)
    (hspan_max : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hspan_txt : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hrx_edge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hrx_nxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (hflight : TcpLayerTopInv.FlightWf lwE c.flight c.incarnation.send.iss.val
      c.incarnation.send.una.val c.incarnation.send.max.val (textStart c + c.send_buffer.len.val))
    (hsend_end : textStart c + c.send_buffer.len.val < seq.LIMIT.val)
    (hiss_min : seq.CYCLE.val ≤ c.incarnation.send.iss.val) :
    ∃ c1 : conn.Conn B E,
      output.Conn.sent bR bM eR eM c b now = ok c1 ∧
      SentCorePreserved c c1 ∧ SentFlightPost lwE bR bM c c1 b.plan := by
  have hiss_pos : 0 < c.incarnation.send.iss.val := by
    have cycle := seq.CYCLE_val
    omega
  by_cases acked : 0 < b.plan.text.val → c.incarnation.send.iss.val < c.incarnation.send.una.val
  · obtain ⟨c1, run, core, wf, beforeSyn, shrinks⟩ := sent_total_and_core_at bR bM eR eM lwE c b len
      now ready hcms hsack hspan_max hspan_txt hrx_sh hrx_edge_lt hrx_nxt_le hmss
      c.incarnation.send.iss.val hflight
      (fun positive => Nat.lt_of_lt_of_le (acked positive) (hspan_txt positive).1) hsend_end
    refine ⟨c1, run, core, ⟨fun _ => ?_, beforeSyn, shrinks⟩⟩
    rw [core.send_iss_eq]
    exact wf
  · obtain ⟨c1, run, core, _, beforeSyn, shrinks⟩ := sent_total_and_core_at bR bM eR eM lwE c b len
      now ready hcms hsack hspan_max hspan_txt hrx_sh hrx_edge_lt hrx_nxt_le hmss 0
      (hflight.mono (Nat.le_refl _) (Nat.le_refl _) (fun syn => Nat.lt_of_le_of_lt (Nat.zero_le _) syn))
      (fun positive => Nat.lt_of_lt_of_le hiss_pos
        (Nat.le_trans ready.iss_una (hspan_txt positive).1)) hsend_end
    exact ⟨c1, run, core, ⟨fun fact => (acked fact).elim, beforeSyn, shrinks⟩⟩

end WriteSentEmitTotal

#print axioms sent_total_and_core_at
#print axioms sent_total_and_core
end TcpLayerTopTimersRowEmit
