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
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read.NativeReceiveRttSample
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false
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
  have afterFour : HasFourTuple after.state := by
    rw [state]
    exact (TcpLayerTopDataGeneralGoTakesText.takesText_ackedState established.takesText).hasFourTuple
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
  · simp only [ackRttSample, picked, true_and, ↓reduceIte, Option.some.injEq] at selected
    subst sample
    have flight : c.send.max.val - c.send.una.val < 2147483648 :=
      Nat.lt_of_le_of_lt env.flight_le (by decide)
    have cleared : after.karn.active = false := by
      apply Bool.eq_false_iff.mpr
      intro stillActive
      have beyond := (marker.2.2 stillActive).2
      exact (Nat.not_lt_of_ge picked.2.1) beyond
    obtain ⟨acks, i, sent, more, index, entry, stream, covered, elapsed, once⟩ :=
      karn_sample_history matched four picked.1 env.iss_le_una flight
        picked.2.1 inRange postUna clock
    exact ⟨update, ⟨picked.2.2, Or.inl rfl⟩, cleared,
      acks, Or.inl ⟨i, sent, more, index, entry, stream, covered, elapsed, once⟩⟩
  · by_cases hka : c.karn.active = true ∧ c.karn.seq.val ≤ ack.val
    · have hnsent : ¬ c.karn.sent_at.val ≤ c.now.val := fun h => picked ⟨hka.1, hka.2, h⟩
      simp [ackRttSample, hka, hnsent] at selected
    · simp [ackRttSample, hka, stamps] at selected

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
    (hinact : c.karn.active = false)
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
    have wasActive := (marker.2.2 active).1
    rw [hinact] at wasActive
    cases wasActive
  have hnokarn : ¬ (c.karn.active = true ∧ c.karn.seq.val ≤ ack.val) := by
    intro h; rw [hinact] at h; cases h.1
  by_cases accepted : (core.num.U32.wrapping_sub tv echo).val < 2147483648
  · simp only [ackRttSample, hnokarn, ↓reduceIte, enabled, stamps, accepted, Option.some.injEq] at selected
    subst sample
    have hval : (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val).toNat =
        (core.num.U32.wrapping_sub tv echo).val := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le accepted (by decide))]
    refine ⟨update, ⟨Nat.zero_le _, Or.inl rfl⟩, cleared, ackNew, Or.inr
      ⟨negotiated, _, ticks, by rw [hval]; exact accepted, ?_⟩⟩
    change (core.num.U32.wrapping_sub tv echo).val - 0 = _
    rw [Nat.sub_zero, hval]
  · have rejected : ackRttSample c seg.stamps ack tv = none := by
      simp only [ackRttSample, hnokarn, ↓reduceIte, enabled, stamps, accepted]
    rw [rejected] at selected
    cases selected

#print axioms advancing_ack_timestamp_sample_history

end C2Keep
end TcpLayerTopDataGeneralGoHost
