import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost
open TcpLayerArrive (ok_inj)

section C2Keep
open TcpLayerTopDataGeneralGo
open TcpLayerArrive (bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass zeroWindowAllow)
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)

/-! # TcpLayerTopDataGeneralGoHost: the send state and history an advancing ACK leaves, and its Karn and Timestamps samples -/

open TcpLayerTopDataGeneralGoAckBuf in
theorem advancing_ack_send_readback {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c after row : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (established : TcpLayerTopDataGeneralGoTakesText.AdvKept c seg)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (frame : ackView row = ackView after) :
    ack.val ≤ c.send.max.val ∧ after.now = c.now ∧
    row.send.iss = c.send.iss ∧ row.send.una.val = ack.val ∧
    row.send.max = c.send.max ∧ row.send.fin = c.send.fin ∧
    row.send_buffer.len.val = c.send_buffer.len.val - (min ack.val (finAt c) - textStart c) ∧
    (∀ k, k < row.send_buffer.len.val →
      ringByteAt lwB row.send_buffer k =
        ringByteAt lwB c.send_buffer ((min ack.val (finAt c) - textStart c) + k)) ∧
    after.agreed = c.agreed ∧ after.state = TcpLayerTopDataGeneralGoTakesText.ackedState c ack ∧
    (c.send.iss.val < c.send.una.val →
      TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c after ack ∧
        TcpLayerTopCloseArriveAckSpec.AckRttObservation iR iM eR eM
          c seg.stamps c.incarnation.send.una ack after.rtt env.rtt_valid) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨actual, step, result, selected, actualLift, outside, inside, _, _, _, _, window, _, _, karn, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c seg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded flight
  rw [lifted] at actualLift
  have sameAck := TcpLayerArrive.ok_inj actualLift
  subst actual
  rw [run] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst step result
  have inRangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    inRangeInside.window_range
  have inRangeFacts := inside inRangeInside
  have iss := inRangeFacts.iss_kept
  have una := inRangeFacts.una_after
  have maxSeq := inRangeFacts.max_kept
  have afterNow := inRangeFacts.clock_kept
  have afterAgreed := inRangeFacts.agreed_kept
  have afterFin := inRangeFacts.fin_transition
  have phase : after.send.fin = c.send.fin ∧
      after.state = TcpLayerTopDataGeneralGoTakesText.ackedState c ack := by
    have result := TcpLayerTopDataGeneralGoTakesText.takesText_after_ack (ack := ack)
      established.takesText afterFin
    exact ⟨result.fin, result.state⟩
  have send : row.send = after.send := congrArg (fun fields => fields.2.1) frame
  have buffer : after.send_buffer.len.val =
      c.send_buffer.len.val - (min ack.val (finAt c) - textStart c) ∧
      ∀ k, k < after.send_buffer.len.val →
        ringByteAt lwB after.send_buffer k =
          ringByteAt lwB c.send_buffer ((min ack.val (finAt c) - textStart c) + k) := by
    have actualBuffer := (window inRangeInside).2.2.1 advancing
    cases h : c.send.fin <;> simpa only [finAt, textStart, h] using actualBuffer
  have sendBuffer : row.send_buffer = after.send_buffer := congrArg (fun fields => fields.1.2) frame
  rw [send, sendBuffer]
  exact ⟨inRange.2, afterNow, iss, by rw [una]; simp only [advancing, ↓reduceIte],
    maxSeq, phase.1, buffer.1, buffer.2, afterAgreed, phase.2, fun syn =>
      (TcpLayerTopDataGeneralGoTakesText.advKept_ack_adv lwB lwE env run
        ⟨established.1, established.kept⟩ lifted inRange
        (fun _ => syn)).1 syn advancing⟩

open TcpLayerTopDataProcBurst in
/-- A native RTT update and the endpoint history that accounts for its duration. -/
def NativeReceiveRttSample {B E : Type} (c after : conn.Conn B E) (inc : Inc Msg) (x : Rx)
    (sample : fictionet_core.rtt.TcpSample) (valid : (RttProofs.config c.rtt_config).Valid) : Prop :=
  RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
    ⟨RttProofs.config c.rtt_config, valid⟩ (RttProofs.tcp c.rtt) (RttProofs.sample sample) ∧
  (RttProofs.sample sample).Eligible ∧ after.karn.active = false ∧
  ReceiveRttWitness inc.agreed (entries inc.log) x
    (sample.acknowledged_at.val - sample.sent_at.val)

end C2Keep
end TcpLayerTopDataGeneralGoHost
