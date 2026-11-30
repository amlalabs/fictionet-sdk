import TcpLayerCalls
import TcpLayerTopDataGeneralGoAckArm
import TcpLayerTopDataGeneralGoAckBuf
import TcpLayerTopDataSend
import TcpLayerTopDataGeneralRowWith
import TcpLayerTopDataGeneralDefs
import TcpLayerTopDataGeneralGoTextBounds

import TcpLayerTopCloseArriveTextSpecTextSteps

import TcpLayerTopHandshakeSynSentDropSpec
import TcpLayerTopDataGeneralGoHostAckView

/-! # TcpLayerTopDataGeneralGoHost: the send state and history an advancing ACK leaves, and its Karn and Timestamps samples -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost
open TcpLayerArrive (ok_inj)

section C2Keep
open TcpLayerTopDataGeneralGo
open TcpLayerArrive (bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass zeroWindowAllow)
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)

open TcpLayerTopDataGeneralGoAckBuf in
theorem advancing_ack_send_readback {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c after row : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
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
    after.agreed = c.agreed ∧ after.state = c.state ∧
    (c.send.iss.val < c.send.una.val →
      TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c after ack ∧
        TcpLayerTopCloseArriveAckSpec.AckRttObservation iR iM eR eM
          c seg.stamps ack after.rtt env.rtt_valid) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨actual, step, result, selected, actualLift, outside, inside, _, _, _, _, window, _, _, karn, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c seg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded flight
  rw [lifted] at actualLift
  have sameAck := TcpLayerArrive.ok_inj actualLift
  subst actual
  rw [run] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst step result
  have inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  obtain ⟨-, -, -, -, -, -, -, -, -, iss, una, maxSeq, _, _, _, afterNow, _, afterAgreed, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterFin⟩ :=
    inside inRange
  have phase : after.send.fin = c.send.fin ∧ after.state = c.state := by
    obtain ⟨ordinary, acknowledged⟩ := afterFin
    have notClosing : c.state ≠ .Closing := established.ne_closing
    have notLast : c.state ≠ .LastAck := established.ne_lastAck
    by_cases finAcked : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) = true
    · have notFinWait : c.state ≠ .FinWait1 := fun h =>
        Bool.noConfusion (finAcked.symm.trans
          (((established.2 (by rw [h]; intro e; cases e)).2 ack lifted).1 h))
      have result := (acknowledged finAcked).2.2.2 notFinWait notClosing notLast
      exact ⟨result.2.2.2.2.2.1, result.2.1⟩
    · have result := ordinary (Bool.eq_false_iff.mpr finAcked)
      exact ⟨result.2.2.2.2.2.1, result.2.1⟩
  have send : row.send = after.send := congrArg (fun fields => fields.2.1) frame
  have buffer : after.send_buffer.len.val =
      c.send_buffer.len.val - (min ack.val (finAt c) - textStart c) ∧
      ∀ k, k < after.send_buffer.len.val →
        ringByteAt lwB after.send_buffer k =
          ringByteAt lwB c.send_buffer ((min ack.val (finAt c) - textStart c) + k) := by
    have actualBuffer := (window inRange).2.2.1 advancing
    cases h : c.send.fin <;> simpa only [finAt, textStart, h] using actualBuffer
  have sendBuffer : row.send_buffer = after.send_buffer := congrArg (fun fields => fields.1.2) frame
  rw [send, sendBuffer]
  exact ⟨inRange.2, afterNow, iss, by rw [una]; simp only [advancing, ↓reduceIte],
    maxSeq, phase.1, buffer.1, buffer.2, afterAgreed, phase.2, fun syn =>
      (TcpLayerTopDataGeneralGoTakesText.advKept_ack_adv lwB lwE env run established lifted inRange
        syn).1 advancing⟩

open TcpLayerTopDataProcBurst in
/-- A native RTT update and the endpoint history that accounts for its duration. -/
def NativeReceiveRttSample {B E : Type} (c after : conn.Conn B E) (inc : Inc Msg) (x : Rx)
    (sample : fictionet_core.rtt.TcpSample) (valid : (RttProofs.config c.rtt_config).Valid) : Prop :=
  RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
    ⟨RttProofs.config c.rtt_config, valid⟩ (RttProofs.tcp c.rtt) (RttProofs.sample sample) ∧
  (RttProofs.sample sample).Eligible ∧ after.karn.active = false ∧
  ReceiveRttWitness inc.agreed (entries inc.log) x
    (sample.acknowledged_at.val - sample.sent_at.val)

open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog in

private theorem advancing_ack_history_readback {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival} {x : Rx} (m : RecvMore)
    {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (established : TcpLayerTopDataGeneralGoTakesText.AdvKept c seg) (synAcked : c.send.iss.val < c.send.una.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (decode : SegRel seg arv.segment) (noSyn : arv.segment.header.flags.syn = false)
    (isAck : arv.segment.header.flags.ack = true)
    (arrival : x.arrival = arv) (process : x.d.action = .process)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack) (advancing : c.send.una.val < ack.val) :
    ack.val ≤ c.send.max.val ∧
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val ∧
    acksNew inc.agreed inc.proto x = true ∧
    TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c after ack ∧
    AckRttObservation iR iM eR eM c seg.stamps ack after.rtt env.rtt_valid := by
  obtain ⟨inRange, _, iss, una, maxSeq, _, _, _, _, state, observations⟩ :=
    advancing_ack_send_readback (row := after) lwB lwE env established run lifted advancing rfl
  have afterFour : HasFourTuple after.state := by rw [state]; exact established.hasFourTuple
  have sent := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) lwB lwE env
    matched established.takesText synAcked shift decode noSyn isAck arrival process run rfl afterFour
    (by rw [iss, maxSeq]; have := env.una_le_max; omega)
  have postUna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have value := sent.2.1
    rw [una, proto_procInc,
      show (procInc inc [Entry.received x m]).agreed = inc.agreed from rfl] at value
    simpa only [proj, List.filterMap_nil, List.append_nil] using value
  have flight := env.flight_le
  have ackNew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, postUna, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt advancing) (by omega),
      Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> omega
  exact ⟨inRange, postUna, ackNew, observations synAcked⟩

open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog TcpLayerTopDataProcBurst in

/-- A native Karn sample uses the elapsed time of its original send in the
actual endpoint history. -/
theorem advancing_ack_karn_sample_history {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival} {x : Rx} (m : RecvMore)
    {seg : arrive.Seg} {ack : U64} {tv : U32} {sample : fictionet_core.rtt.TcpSample}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (established : TcpLayerTopDataGeneralGoTakesText.AdvKept c seg) (synAcked : c.send.iss.val < c.send.una.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (decode : SegRel seg arv.segment) (noSyn : arv.segment.header.flags.syn = false)
    (isAck : arv.segment.header.flags.ack = true)
    (arrival : x.arrival = arv) (process : x.d.action = .process) (clock : x.t = c.now.val)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack) (advancing : c.send.una.val < ack.val)
    (stamps : c.agreed.stamps = .Off)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (selected : ackRttSample c seg.stamps ack tv = some sample) :
    NativeReceiveRttSample c after inc x sample env.rtt_valid := by
  obtain ⟨inRange, postUna, _, marker, observation⟩ :=
    advancing_ack_history_readback lwB lwE m env matched established synAcked shift
      decode noSyn isAck arrival process run lifted advancing
  have update := observation tv tsval
  rw [selected] at update
  have four : HasFourTuple c.state := established.hasFourTuple
  by_cases picked : c.karn.active = true ∧ c.karn.seq.val ≤ ack.val ∧
      c.karn.sent_at.val ≤ c.now.val
  · simp only [ackRttSample, stamps, picked, true_and, ↓reduceIte, Option.some.injEq] at selected
    subst sample
    have flight : c.send.max.val - c.send.una.val < 2147483648 :=
      Nat.lt_of_le_of_lt env.flight_le (by decide)
    have cleared : after.karn.active = false := by
      apply Bool.eq_false_iff.mpr
      intro stillActive
      have beyond := (marker.2.2 stillActive).2.1
      exact (Nat.not_lt_of_ge picked.2.1) beyond
    obtain ⟨acks, i, sent, more, index, entry, stream, covered, elapsed, once⟩ :=
      karn_sample_history matched four picked.1 env.iss_le_una flight
        picked.2.1 inRange postUna clock
    exact ⟨update, ⟨picked.2.2, Or.inl rfl⟩, cleared,
      acks, Or.inl ⟨i, sent, more, index, entry, stream, covered, elapsed, once⟩⟩
  · simp [ackRttSample, stamps, picked] at selected

#print axioms advancing_ack_karn_sample_history

open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataProcBurst in
/-- An advancing timestamp sample is the decision's own sample (RFC 7323
section 4.1: the timestamp clock less the echoed TSecr), with its age below
2^31. -/
theorem advancing_ack_timestamp_sample_history {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival} {x : Rx} (m : RecvMore)
    {seg : arrive.Seg} {ack : U64} {tv : U32} {sample : fictionet_core.rtt.TcpSample}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (established : TcpLayerTopDataGeneralGoTakesText.AdvKept c seg) (synAcked : c.send.iss.val < c.send.una.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (decode : SegRel seg arv.segment) (noSyn : arv.segment.header.flags.syn = false)
    (isAck : arv.segment.header.flags.ack = true)
    (arrival : x.arrival = arv) (process : x.d.action = .process)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack) (advancing : c.send.una.val < ack.val)
    {value echo : U32}
    (enabled : c.agreed.stamps = .On) (stamps : seg.stamps = some (value, echo))
    (negotiated : tsOkNow inc.agreed inc.proto = true)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (ticks : x.d.rttSampleTicks = some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val))
    (selected : ackRttSample c seg.stamps ack tv = some sample) :
    NativeReceiveRttSample c after inc x sample env.rtt_valid := by
  obtain ⟨_, _, ackNew, marker, observation⟩ :=
    advancing_ack_history_readback lwB lwE m env matched established synAcked shift
      decode noSyn isAck arrival process run lifted advancing
  have update := observation tv tsval
  rw [selected] at update
  have cleared : after.karn.active = false := by
    apply Bool.eq_false_iff.mpr
    intro active
    have off := (marker.2.2 active).2.2
    rw [enabled] at off
    cases off
  by_cases accepted : (core.num.U32.wrapping_sub tv echo).val < 2147483648
  · simp only [ackRttSample, enabled, stamps, accepted, ↓reduceIte, Option.some.injEq] at selected
    subst sample
    have hval : (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val).toNat =
        (core.num.U32.wrapping_sub tv echo).val := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le accepted (by decide))]
    refine ⟨update, ⟨Nat.zero_le _, Or.inl rfl⟩, cleared, ackNew, Or.inr
      ⟨negotiated, _, ticks, by rw [hval]; exact accepted, ?_⟩⟩
    change (core.num.U32.wrapping_sub tv echo).val - 0 = _
    rw [Nat.sub_zero, hval]
  · have rejected : ackRttSample c seg.stamps ack tv = none := by
      simp only [ackRttSample, enabled, stamps, accepted, ↓reduceIte]
    rw [rejected] at selected
    cases selected

#print axioms advancing_ack_timestamp_sample_history

end C2Keep

end TcpLayerTopDataGeneralGoHost
