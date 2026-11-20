module

public import QuicPacketAckRecovery
public import QuicPacketLossWitness
import QuicRttTimers
import QuicRttAck
import QuicStreamSend

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape QuicPacketAckRecovery
open QuicPacketLoss.Witness (empty data addU64 addUsize writeRow)

namespace QuicPacketAckRecovery.Witness

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def added (space : PacketSpace) (row size : Usize) (number time flight : U64) : PacketSpace :=
  { space with
    next := number
    len := size
    sent_time := space.sent_time.set row time
    sent_bytes := space.sent_bytes.set row 32#u64
    sent_outstanding := space.sent_outstanding.set row true
    sent_eliciting := space.sent_eliciting.set row true
    sent_stream := space.sent_stream.set row 0#u64
    sent_offset := space.sent_offset.set row 0#u64
    sent_stream_bytes := space.sent_stream_bytes.set row 0#u64
    sent_fin := space.sent_fin.set row false
    sent_acknowledged := space.sent_acknowledged.set row false
    in_flight := flight }

def first : PacketSpace := added empty 0#usize 1#usize 1#u64 10#u64 32#u64
def second : PacketSpace := added first 1#usize 2#usize 2#u64 20#u64 64#u64

private theorem record (space : PacketSpace) (row size : Usize) (next time flight : U64)
    (inside : row.val < 128) (tail : space.head.val + space.len.val = row.val)
    (sizeStep : space.len.val + 1 = size.val) (nextStep : space.next.val + 1 = next.val)
    (charge : space.in_flight.val + 32 = flight.val) :
    space.record_packet time 32#u64 data = ok (space.next, added space row size next time flight) := by
  have modulo : row % SENT_SLOTS = ok row := by
    obtain ⟨result, ran, exactMod⟩ := TableProofs.ok_of_spec
      (Usize.rem_spec (x := row) (y := SENT_SLOTS) (by rw [SENT_SLOTS]; decide))
    have same : result = row := UScalar.eq_of_val_eq (by
      simpa only [SENT_SLOTS, show (128#usize : Usize).val = 128 from rfl,
        Nat.mod_eq_of_lt inside] using exactMod)
    rwa [same] at ran
  unfold PacketSpace.record_packet added data
  rw [addUsize _ _ row tail, bind_ok, modulo, bind_ok]
  simp only [writeRow _ row _ inside, bind_ok, Bool.false_eq_true, ↓reduceIte,
    addUsize space.len 1#usize size sizeStep, addU64 space.next 1#u64 next nextStep,
    addU64 space.in_flight 32#u64 flight charge]

def tally : Summary := ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩
def markedSummary : Summary :=
  { tally with acked := 1#u64, newly_eliciting := true, visited := 1#u64, ranges := 1#u64 }
def marked : PacketSpace :=
  { second with
    sent_acknowledged := second.sent_acknowledged.set 0#usize true
    sent_outstanding := second.sent_outstanding.set 0#usize false
    in_flight := 32#u64 }
def noted : PacketSpace := { marked with acked_any := true, largest_acked := 0#u64 }
def ack : Slice U8 := Slice.from [2#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
def context : AckContext := ⟨100#u64, 3#u8, 25#u64, .Confirmed, .Client, .Complete⟩
def read : AckRead := ⟨5#usize, 0#u64, 0#u64, some 10#u64⟩

private theorem secondRing : QuicShapeProofs.Ring second := by
  change 2 ≤ 128 ∧ 0 < 128 ∧ 0 + 2 = 2 ∧ 2 < 2 ^ 62
  decide

private theorem notedRing : QuicShapeProofs.Ring noted := secondRing

private theorem markOne : second.acknowledge 0#u64 tally =
    ok (marked, { markedSummary with ranges := 0#u64 }) := by
  have counterFits : 0 < U64.max := by scalar_tac
  obtain ⟨⟨space, stats⟩, ran, row, rowEq, framed, visits, effect, recovery⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.acknowledge_exact second secondRing 0#u64 tally (by decide) (by decide)
      counterFits (fun _ => counterFits))
  have atZero : row = 0#usize := UScalar.eq_of_val_eq rowEq
  subst row
  dsimp only at effect recovery
  obtain ⟨state, count, charge⟩ := effect
  obtain ⟨eliciting, newly⟩ := recovery
  have flight : space.in_flight = 32#u64 := UScalar.eq_of_val_eq charge
  have countEq : stats.acked = 1#u64 := UScalar.eq_of_val_eq count
  have visitedEq : stats.visited = 1#u64 := UScalar.eq_of_val_eq visits
  have elicitingEq : stats.newly_eliciting = true := eliciting
  rw [flight] at state
  rw [countEq, visitedEq, elicitingEq, newly] at framed
  dsimp only at framed
  rwa [state, framed] at ran

private theorem readOctet (pos next : Usize) (inside : pos.val < ack.length)
    (atByte : ack.index_usize pos = ok 0#u8) (nextEq : pos.val + 1 = next.val) :
    read_varint ack pos = ok (some (0#u64, next)) := by
  obtain ⟨_, ran, value, finish, rfl, valueEq, finishEq⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.read_varint_octet_spec ack pos 0#u8 inside atByte (by decide))
  rw [ran, UScalar.eq_of_val_eq (j := 0#u64) valueEq,
    UScalar.eq_of_val_eq (j := next) (finishEq.trans nextEq)]

private theorem zeroSub : (0#u64 : U64) - 0#u64 = ok 0#u64 := by
  obtain ⟨value, ran, exactDiff, _⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := 0#u64) (y := 0#u64) (by decide))
  rwa [UScalar.eq_of_val_eq (j := 0#u64) exactDiff] at ran

private theorem rangesRead : second.read_ranges ack 5#usize 0#u64 0#u64 0#u64 tally =
    ok (.Ok 5#usize, marked, markedSummary) := by
  have lenCast : UScalar.cast .U64 second.len = 2#u64 := by
    apply UScalar.eq_of_val_eq
    rw [QuicStreamSend.usize_u64]
    rfl
  have last : (2#u64 : U64) - 1#u64 = ok 1#u64 := by
    obtain ⟨value, ran, exactDiff, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := 2#u64) (y := 1#u64) (by decide))
    rwa [UScalar.eq_of_val_eq (j := 1#u64) exactDiff] at ran
  have rangeRun : second.mark_range 0#u64 0#u64 tally =
      ok (marked, { markedSummary with ranges := 0#u64 }) := by
    unfold PacketSpace.mark_range
    simp (config := { decide := true }) only [↓reduceIte, lift, bind_ok, lenCast,
      addU64 second.base 2#u64 2#u64 rfl, last]
    rw [PacketSpace.mark_range_loop.eq_1]
    simp (config := { decide := true }) only [↓reduceIte, markOne, bind_ok,
      addU64 0#u64 1#u64 1#u64 rfl]
    simp only [uncurry_apply_pair]
    rw [PacketSpace.mark_range_loop.eq_1]
    simp (config := { decide := true }) only [↓reduceIte]
  unfold PacketSpace.read_ranges
  rw [rangeRun, bind_ok]
  simp only [uncurry_apply_pair, addU64 0#u64 1#u64 1#u64 rfl, bind_ok]
  rw [PacketSpace.read_ranges_loop.eq_1]
  simp (config := { decide := true }) only [↓reduceIte, bind_ok]
  rfl

private theorem decoded (streams : Streams) :
    second.read_ack_frame streams ack 1#usize false tally =
      ok (.Ok read, noted, streams, markedSummary) := by
  have fresh : second.unacknowledged_sent_at 0#u64 = ok (some 10#u64) := by
    obtain ⟨found, ran, exactValue⟩ := TableProofs.ok_of_spec
      (unacknowledged_sent_at_spec second 0#u64 secondRing)
    have exactFound : found = some 10#u64 := by
      simpa [unacknowledged, sentAt, physicalSlot, second, first, added, empty,
        QuicShapeProofs.ackSlot, Array.repeat, List.getD] using exactValue
    rwa [exactFound] at ran
  have preflight : validate_ack_ranges ack 5#usize 0#u64 0#u64 = ok (some 5#usize) := by
    unfold validate_ack_ranges
    rw [validate_ack_ranges_loop.eq_1]
    simp (config := { decide := true }) only [↓reduceIte]
  unfold PacketSpace.read_ack_frame
  simp (config := { decide := true, autoUnfold := true }) only [bind_ok,
    readOctet 1#usize 2#usize (by decide) rfl rfl,
    readOctet 2#usize 3#usize (by decide) rfl rfl,
    readOctet 3#usize 4#usize (by decide) rfl rfl,
    readOctet 4#usize 5#usize (by decide) rfl rfl,
    zeroSub, ↓reduceIte, skip_ecn, preflight, fresh, rangesRead,
    show marked.note_largest_acked 0#u64 = ok noted by rfl,
    PacketSpace.acknowledge_fins, read]

/-- Two translated sends followed by ACK zero take the first RTT sample and reset the timer. -/
theorem ack_recovery_run (streams : Streams) (timer : U64) :
    PacketSpace.new = ok empty ∧
    empty.record_packet 10#u64 32#u64 data = ok (0#u64, first) ∧
    first.record_packet 20#u64 32#u64 data = ok (1#u64, second) ∧
    ∃ initial final,
      fictionet_core.rtt.quic.Quic.new ⟨333#u64, 1#u64⟩ = ok initial ∧
      read_ack_step second streams ⟨⟨initial, timer⟩, tally, Responses.Fit⟩ ack 1#usize false context =
        ok (.Ok 5#usize, noted, streams, ⟨final, markedSummary, Responses.Fit⟩) ∧
      final.rtt.sampled = true ∧
      final.rtt.latest.val = 90 ∧ final.rtt.smoothed.val = 90 ∧
      final.rtt.variation.val = 45 ∧ final.timer_set.val = 100 := by
  refine ⟨rfl, record empty 0#usize 1#usize 1#u64 10#u64 32#u64 (by decide) rfl rfl rfl rfl,
    record first 1#usize 2#usize 2#u64 20#u64 64#u64 (by decide) rfl rfl rfl rfl, ?_⟩
  obtain ⟨initial, created, initialState⟩ := TableProofs.ok_of_spec
    (QuicRttProofs.initial_spec ⟨333#u64, 1#u64⟩)
  obtain ⟨delay, decodedDelay, delayValue⟩ := TableProofs.ok_of_spec
    (QuicRttTimers.ack_delay_spec context.ack_delay_exponent read.delay)
  have zeroDelay : delay = some 0#u128 := by
    cases delay with
    | none => simp [context, read, RttSpec.decodeAckDelay, RttSpec.ackDelayMillis] at delayValue
    | some value =>
      simp [context, read, RttSpec.decodeAckDelay, RttSpec.ackDelayMillis] at delayValue
      exact congrArg some (UScalar.eq_of_val_eq delayValue)
  rw [zeroDelay] at decodedDelay
  obtain ⟨rtt, received, sampled⟩ := TableProofs.ok_of_spec
    (QuicRttAck.receive_spec initial ⟨false, false⟩
      (recoveryAck noted read tally markedSummary context 0#u128))
  have values : rtt.sampled = true ∧ rtt.latest.val = 90 ∧ rtt.smoothed.val = 90 ∧ rtt.variation.val = 45 := by
    rw [initialState] at sampled
    have result : QuicRttProofs.state rtt = ⟨true, 90, 90, 90, 45, 0⟩ := by
      simpa [recoveryAck, recoveryTable, recoveryNumber, recoveryPacket, recoverySentAt,
        read, context, markedSummary, tally, QuicRttAck.observation, QuicRttAck.packetRows,
        QuicRttProofs.packet, QuicRttProofs.space, QuicRttProofs.choice, QuicRttProofs.config,
        RttSpec.Quic.receive, RttSpec.Quic.initial, RttSpec.Quic.sample,
        RttSpec.Quic.newlyAcknowledged, RttSpec.Quic.highest, RttSpec.Quic.update,
        RttSpec.Quic.acknowledgedCount] using sampled
    exact ⟨congrArg RttSpec.Quic.State.sampled result, congrArg RttSpec.Quic.State.latest result,
      congrArg RttSpec.Quic.State.smoothed result, congrArg RttSpec.Quic.State.variation result⟩
  have recovered := ack_recovery_spec ⟨initial, timer⟩ noted read tally markedSummary context
    (by simp [read])
  have recoveryRun : ack_recovery ⟨initial, timer⟩ noted read tally markedSummary context =
      ok ⟨rtt, 100#u64⟩ := by
    rw [ite_eq_right (show markedSummary.acked ≠ tally.acked by decide),
      decodedDelay, bind_ok] at recovered
    dsimp only [] at recovered
    rw [received, bind_ok] at recovered
    exact recovered
  refine ⟨initial, ⟨rtt, 100#u64⟩, created, ?_, values.1, values.2.1, values.2.2.1, values.2.2.2, rfl⟩
  simp only [read_ack_step, show { tally with newly_eliciting := false } = tally from rfl,
    decoded, bind_ok, uncurry_apply_pair, recoveryRun]
  rfl

#print axioms ack_recovery_run

/-- A confirmed constructor, two recorded sends, and one complete ACK payload
exercise the public frame walk and its first RTT sample. -/
theorem read_frames_run :
    ∃ initial after final,
      Connection.new QuicPacketTransitions.crypto QuicPacketTransitions.config
        QuicPacketTransitions.key QuicPacketTransitions.iv
        QuicPacketTransitions.key QuicPacketTransitions.iv = ok (some initial) ∧
      initial.phase = .Confirmed ∧
      initial.application.record_packet 10#u64 32#u64 data = ok (0#u64, first) ∧
      first.record_packet 20#u64 32#u64 data = ok (1#u64, second) ∧
      read_frames second initial.streams initial.peer_ids initial.link initial.crypto
        initial.recovery ack context =
        ok (.Ok markedSummary, after, initial.streams, initial.peer_ids, initial.link,
          initial.crypto, final) ∧
      final.rtt.sampled = true ∧ final.rtt.latest.val = 90 ∧
      final.rtt.smoothed.val = 90 ∧ final.rtt.variation.val = 45 ∧
      final.timer_set = 100#u64 := by
  obtain ⟨initial, constructed, _, confirmed, _, initialSpace, _, initialRecovery⟩ :=
    QuicPacketTransitions.confirmed_constructor_run
  obtain ⟨emptyRun, sentFirst, sentSecond, estimates, final, created, stepped,
      sampled, latest, smoothed, variation, timer⟩ :=
    ack_recovery_run initial.streams initial.recovery.timer_set
  have emptySpace : initial.application = empty :=
    Result.ok_injective (initialSpace.symm.trans emptyRun)
  have exactInitial : fictionet_core.rtt.quic.Quic.new ⟨333#u64, 1#u64⟩ =
      ok initial.recovery.rtt := by
    rw [initialRecovery]
    exact QuicPacketTransitions.initial_rtt_run
  have estimatesEq := Result.ok_injective (created.symm.trans exactInitial)
  have startingRecovery : (⟨estimates, initial.recovery.timer_set⟩ : Recovery) =
      initial.recovery := by
    rw [estimatesEq]
  rw [startingRecovery] at stepped
  have recovered : ack_recovery initial.recovery noted read tally markedSummary context =
      ok final := by
    simp only [read_ack_step, show { tally with newly_eliciting := false } = tally from rfl,
      decoded, bind_ok, uncurry_apply_pair] at stepped
    change (do
      let result ← ack_recovery initial.recovery noted read tally markedSummary context
      ok (core.result.Result.Ok 5#usize, noted, initial.streams,
        ({ recovery := result, summary := markedSummary, responses := Responses.Fit } : Walk))) =
      ok (core.result.Result.Ok 5#usize, noted, initial.streams,
        { recovery := final, summary := markedSummary, responses := Responses.Fit }) at stepped
    generalize ack_recovery initial.recovery noted read tally markedSummary context = result at stepped ⊢
    cases result <;> simp_all
  have delay : rtt_loss_delay final.rtt = ok 102#u64 := by
    have latestWord : final.rtt.latest = 90#u64 := UScalar.eq_of_val_eq latest
    have smoothedWord : final.rtt.smoothed = 90#u64 := UScalar.eq_of_val_eq smoothed
    simp only [rtt_loss_delay, fictionet_core.rtt.quic.Quic.smoothed_rtt,
      fictionet_core.rtt.quic.Quic.latest_rtt, sampled, latestWord, smoothedWord,
      lift, bind_ok, ↓reduceIte, lt_self_iff_false, core.num.U64.div_ceil]
    obtain ⟨part, divided, partValue⟩ := TableProofs.ok_of_spec
      (UScalar.div_ceil.spec (90#u64) (8#u64) (by decide))
    have partEq : part = 12#u64 := by
      apply UScalar.eq_of_val_eq
      rw [partValue, Nat.ceilDiv_eq_add_pred_div]
      decide
    have added : core.num.U64.saturating_add 90#u64 12#u64 = 102#u64 := by
      apply UScalar.eq_of_val_eq
      rw [core.num.U64.saturating_add_val_eq]
      rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      decide
    simp (config := { decide := true }) [divided, partEq, added, bind_ok]
  have noLoss : noted.detect_lost initial.streams context.now_ms 102#u64 markedSummary =
      ok (noted, initial.streams, markedSummary) := by
    exact QuicAckSyntax.detect_lost_at_floor noted initial.streams context.now_ms 102#u64
      markedSummary (by decide)
  have fins : QuicPacketRetention.FinCount noted := by
    unfold QuicPacketRetention.FinCount QuicPacketRetention.finFlags
    decide
  obtain ⟨after, walked, _⟩ := QuicPacketLoss.read_frames_ack_only
    second initial.streams initial.peer_ids initial.link initial.crypto initial.recovery ack false
    context
    noted initial.streams ⟨final, markedSummary, Responses.Fit⟩ read 102#u64 noted initial.streams
    markedSummary rfl
    (by decide) rfl (decoded initial.streams) recovered delay noLoss
    (by change (1#u64 : U64) ≠ 0#u64; decide) notedRing fins
  refine ⟨initial, after, final, constructed, confirmed, ?_, sentSecond, ?_,
    sampled, latest, smoothed, variation, UScalar.eq_of_val_eq timer⟩
  · simpa only [emptySpace] using sentFirst
  · simpa only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] using walked

#print axioms read_frames_run

end QuicPacketAckRecovery.Witness
