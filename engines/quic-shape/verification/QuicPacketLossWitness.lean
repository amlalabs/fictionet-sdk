module

public import QuicPacketLoss
public import QuicAckSyntaxWitness
import Table
import QuicStreamSend
import QuicPacketAckRecovery

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape QuicPacketLoss

namespace QuicPacketLoss.Witness

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def empty : PacketSpace :=
  let words := Array.repeat 128#usize 0#u64
  let flags := Array.repeat 128#usize false
  let bounds := Array.repeat 32#usize 0#u64
  ⟨0#u64, 0#u64, false, 0#u64, 0#usize, 0#usize, words, words, flags, flags,
    words, words, words, 0#u64, 0#u64, false, 0#u64, bounds, bounds, 0#usize,
    false, PN_LIMIT, flags, flags, 0#usize, none⟩

def added (space : PacketSpace) (row size : Usize) (number time flight : U64)
    (data : SentStream) : PacketSpace :=
  { space with
    next := number
    len := size
    sent_time := space.sent_time.set row time
    sent_bytes := space.sent_bytes.set row 32#u64
    sent_outstanding := space.sent_outstanding.set row true
    sent_eliciting := space.sent_eliciting.set row true
    sent_stream := space.sent_stream.set row data.row
    sent_offset := space.sent_offset.set row data.offset
    sent_stream_bytes := space.sent_stream_bytes.set row data.length_bytes
    sent_fin := space.sent_fin.set row data.fin
    sent_acknowledged := space.sent_acknowledged.set row false
    fin_packets := 1#usize
    in_flight := flight }

def fin : SentStream := ⟨0#u64, 0#u64, 0#u64, true⟩
def data : SentStream := ⟨0#u64, 0#u64, 0#u64, false⟩

def first : PacketSpace := added empty 0#usize 1#usize 1#u64 5#u64 32#u64 fin
def second : PacketSpace := added first 1#usize 2#usize 2#u64 10#u64 64#u64 data
def third : PacketSpace := added second 2#usize 3#usize 3#u64 45#u64 96#u64 data
def fourth : PacketSpace := added third 3#usize 4#usize 4#u64 50#u64 128#u64 data

theorem addU64 (left right out : U64) (sum : left.val + right.val = out.val) :
    left + right = ok out := by
  have fits : left.val + right.val ≤ U64.max := by rw [sum]; scalar_tac
  obtain ⟨result, ran, exactSum⟩ := TableProofs.ok_of_spec (U64.add_spec fits)
  rwa [UScalar.eq_of_val_eq (exactSum.trans sum)] at ran

theorem addUsize (left right out : Usize) (sum : left.val + right.val = out.val) :
    left + right = ok out := by
  have fits : left.val + right.val ≤ Usize.max := by rw [sum]; scalar_tac
  obtain ⟨result, ran, exactSum⟩ := TableProofs.ok_of_spec (Usize.add_spec fits)
  rwa [UScalar.eq_of_val_eq (exactSum.trans sum)] at ran

private theorem ringSlot (row : Usize) (within : row.val < 128) :
    row % SENT_SLOTS = ok row := by
  have divisor : SENT_SLOTS.val ≠ 0 := by rw [SENT_SLOTS]; decide
  obtain ⟨result, ran, exactMod⟩ := TableProofs.ok_of_spec (Usize.rem_spec (x := row) divisor)
  rw [SENT_SLOTS] at exactMod
  change result.val = row.val % 128 at exactMod
  rw [Nat.mod_eq_of_lt within] at exactMod
  rwa [UScalar.eq_of_val_eq exactMod] at ran

theorem writeRow {T : Type} (rows : Array T 128#usize) (row : Usize) (value : T)
    (inside : row.val < 128) : rows.update row value = ok (rows.set row value) := by
  have present : row.val < rows.val.length := by simpa using inside
  simp [Array.update, List.getElem?_eq_getElem present]
  rfl

theorem record (space : PacketSpace) (sent : SentStream) (row size : Usize)
    (next time flight : U64) (inside : row.val < 128)
    (tail : space.head.val + space.len.val = row.val)
    (sizeStep : space.len.val + 1 = size.val) (nextStep : space.next.val + 1 = next.val)
    (charge : space.in_flight.val + 32 = flight.val)
    (fins : if sent.fin then space.fin_packets.val + 1 = 1 else space.fin_packets.val = 1) :
    space.record_packet time 32#u64 sent = ok (space.next, added space row size next time flight sent) := by
  unfold PacketSpace.record_packet added
  rw [addUsize _ _ row tail, bind_ok, ringSlot row inside, bind_ok]
  simp only [writeRow _ row _ inside, bind_ok, addUsize space.len 1#usize size sizeStep,
    addU64 space.next 1#u64 next nextStep, addU64 space.in_flight 32#u64 flight charge]
  cases sentFin : sent.fin
  · simp only [sentFin, Bool.false_eq_true, ↓reduceIte] at fins ⊢
    rw [bind_ok, UScalar.eq_of_val_eq (j := 1#usize) fins]
  · simp only [sentFin, ↓reduceIte] at fins ⊢
    rw [addUsize _ _ 1#usize fins, bind_ok]

def ack : Slice U8 := Slice.from [3#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac)
def now : U64 := 55#u64
def delay : U64 := 40#u64

def tally : Summary := ⟨false, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩

private theorem readOctet (pos next : Usize) (octet : U8) (value : U64)
    (inside : pos.val < ack.length) (read : ack.index_usize pos = ok octet)
    (small : octet.val < 64) (valueEq : octet.val = value.val) (nextEq : pos.val + 1 = next.val) :
    read_varint ack pos = ok (some (value, next)) := by
  obtain ⟨_, ran, v, n, rfl, vEq, nEq⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.read_varint_octet_spec ack pos octet inside read small)
  rw [ran, UScalar.eq_of_val_eq (vEq.trans valueEq), UScalar.eq_of_val_eq (nEq.trans nextEq)]

private theorem subU64 (left right out : U64) (order : right.val ≤ left.val)
    (diff : left.val - right.val = out.val) : left - right = ok out := by
  obtain ⟨value, ran, exactDiff, _⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := left) (y := right) (by scalar_tac))
  rwa [UScalar.eq_of_val_eq (exactDiff.trans diff)] at ran

def marked : PacketSpace :=
  { fourth with
    sent_acknowledged := fourth.sent_acknowledged.set 3#usize true
    sent_outstanding := fourth.sent_outstanding.set 3#usize false
    in_flight := 96#u64 }

def noted : PacketSpace := { marked with acked_any := true, largest_acked := 3#u64 }
def markedSummary : Summary := { tally with acked := 1#u64, acked_eliciting := 1#u64, newly := 3#u64, visited := 1#u64, ranges := 1#u64 }
def lossSummary : Summary := { markedSummary with visited := 5#u64 }

private theorem fourthRing : QuicShapeProofs.Ring fourth := by
  change 4 ≤ 128 ∧ 0 < 128 ∧ 0 + 4 = 4 ∧ 4 < 2 ^ 62
  decide

private theorem markOne : fourth.acknowledge 3#u64 tally =
    ok (marked, { markedSummary with ranges := 0#u64 }) := by
  have counterFits : 0 < U64.max := by scalar_tac
  obtain ⟨⟨space, stats⟩, ran, row, rowEq, framed, visits, effect, counters⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.acknowledge_exact fourth fourthRing 3#u64 tally (by decide) (by decide)
      counterFits (fun _ => counterFits) (fun _ _ => counterFits))
  have last : row = 3#usize := UScalar.eq_of_val_eq rowEq
  subst row
  dsimp only at effect counters
  obtain ⟨state, count, charge⟩ := effect
  obtain ⟨eliciting, newly⟩ := counters
  have exactFlight : space.in_flight = 96#u64 := UScalar.eq_of_val_eq charge
  have exactCount : stats.acked = 1#u64 := UScalar.eq_of_val_eq count
  have exactVisits : stats.visited = 1#u64 := UScalar.eq_of_val_eq visits
  have exactEliciting : stats.acked_eliciting = 1#u64 := UScalar.eq_of_val_eq eliciting
  rw [exactFlight] at state
  change stats = { tally with visited := stats.visited, acked := stats.acked, acked_eliciting := stats.acked_eliciting, newly := stats.newly } at framed
  rw [exactCount, exactVisits, exactEliciting, newly] at framed
  rwa [state, framed] at ran

private theorem markRange : fourth.mark_range 3#u64 3#u64 tally =
    ok (marked, { markedSummary with ranges := 0#u64 }) := by
  have lenCast : UScalar.cast .U64 fourth.len = 4#u64 := by
    apply UScalar.eq_of_val_eq
    rw [QuicStreamSend.usize_u64]
    rfl
  unfold PacketSpace.mark_range
  simp (config := { decide := true }) only [↓reduceIte,
    lift, bind_ok, lenCast, addU64 fourth.base 4#u64 4#u64 rfl,
    subU64 4#u64 1#u64 3#u64 (by decide) rfl]
  rw [PacketSpace.mark_range_loop.eq_1]
  simp (config := { decide := true }) only [↓reduceIte,
    markOne, bind_ok, addU64 3#u64 1#u64 4#u64 rfl]
  change marked.mark_range_loop { markedSummary with ranges := 0#u64 } 4#u64 3#u64 = _
  rw [PacketSpace.mark_range_loop.eq_1, ite_eq_right (show ¬ (4#u64 : U64) ≤ 3#u64 by decide)]

private theorem rangesRead : fourth.read_ranges ack 4#usize 3#u64 3#u64 0#u64 tally =
    ok (.Ok 4#usize, marked, markedSummary) := by
  unfold PacketSpace.read_ranges
  rw [markRange, bind_ok]
  simp only [uncurry_apply_pair]
  simp only [show (0#u64 : U64) + 1#u64 = ok 1#u64 from addU64 _ _ _ rfl, bind_ok]
  rw [PacketSpace.read_ranges_loop.eq_1, ite_eq_right (show ¬ (0#u64 : U64) > 0#u64 by decide)]
  rw [bind_ok]
  rfl

private theorem slotRead {T : Type} (rows : Array T 128#usize) (row : Usize) (value : T)
    (inside : row.val < 128) (known : rows.val.getD row.val value = value) :
    rows.index_usize row = ok value := by
  have total : rows.index_usize row ⦃ result => result = value ⦄ := by
    step as ⟨result, atRow⟩
    exact (QuicPacketRecovery.getD_read _ _ _ _ inside atRow).symm.trans known
  obtain ⟨result, read, exactValue⟩ := TableProofs.ok_of_spec total
  rwa [exactValue] at read

private def scanFins (streams : Streams) (summary : Summary) (pos : Usize) : Result (Streams × Summary) :=
  PacketSpace.acknowledge_fins_loop 0#usize 4#usize noted.sent_stream
    noted.sent_fin noted.sent_acknowledged streams summary pos

private theorem scanFin (streams : Streams) (summary : Summary) (pos next : Usize)
    (visited : U64) (fin seen : Bool) (inside : pos.val < 4) (nextEq : pos.val + 1 = next.val)
    (countEq : summary.visited.val + 1 = visited.val) (neither : (fin && seen) = false)
    (finBit : noted.sent_fin.val.getD pos.val fin = fin)
    (ackBit : noted.sent_acknowledged.val.getD pos.val seen = seen) :
    scanFins streams summary pos = scanFins streams { summary with visited } next := by
  have within : pos.val < 128 := by omega
  have posFits : pos < 4#usize := by scalar_tac
  unfold scanFins
  conv => lhs; rw [PacketSpace.acknowledge_fins_loop.eq_1]
  rw [ite_eq_left posFits, addUsize 0#usize pos pos (Nat.zero_add _), bind_ok,
    ringSlot pos within, bind_ok, slotRead _ _ _ within finBit, bind_ok,
    slotRead _ _ _ within ackBit, bind_ok, neither]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,
    addU64 summary.visited 1#u64 visited countEq, addUsize pos 1#usize next nextEq]

private theorem finsRead (streams : Streams) :
    noted.acknowledge_fins streams markedSummary = ok (streams, lossSummary) := by
  unfold PacketSpace.acknowledge_fins
  rw [ite_eq_right (show noted.fin_packets ≠ 0#usize by decide)]
  change scanFins streams markedSummary 0#usize = _
  rw [scanFin _ _ 0#usize 1#usize 2#u64 true false (by decide) rfl rfl rfl rfl rfl,
    scanFin _ _ 1#usize 2#usize 3#u64 false false (by decide) rfl rfl rfl rfl rfl,
    scanFin _ _ 2#usize 3#usize 4#u64 false false (by decide) rfl rfl rfl rfl rfl,
    scanFin _ _ 3#usize 4#usize 5#u64 false true (by decide) rfl rfl rfl rfl rfl]
  unfold scanFins
  rw [PacketSpace.acknowledge_fins_loop.eq_1, ite_eq_right (not_lt_of_ge (by rfl))]
  rfl

/-- The witness uses the translated empty-ring constructor and records four
transmissions. ACK 3 loses packets 0 and 1, leaves packet 2 in flight with an
85 ms deadline, and makes the FIN from packet 0 eligible for retransmission. -/
theorem loss_after_ack_run (streams : Streams)
    (finUnacknowledged : streams.send_fin_acknowledged.val.getD 0 false = false) :
    PacketSpace.new = ok empty ∧
    empty.record_packet 5#u64 32#u64 fin = ok (0#u64, first) ∧
    first.record_packet 10#u64 32#u64 data = ok (1#u64, second) ∧
    second.record_packet 45#u64 32#u64 data = ok (2#u64, third) ∧
    third.record_packet 50#u64 32#u64 data = ok (3#u64, fourth) ∧
    ∃ after ready stats,
      (do
        let (out, marked, ready, stats) ← fourth.read_ack_frame streams ack 0#usize false tally
        match out with
        | .Err error => ok (core.result.Result.Err error, marked, ready, stats)
        | .Ok read =>
          let (after, ready, stats) ← marked.detect_lost ready now delay stats
          ok (core.result.Result.Ok read.end, after, ready, stats)) =
        ok (.Ok 4#usize, after, ready, stats) ∧
      after.in_flight.val = 32 ∧ after.loss_time_ms = some 85#u64 ∧
      stats.acked.val = 1 ∧ stats.lost.val = 2 ∧ stats.visited.val = 8 ∧
      stats.acked_eliciting.val = 1 ∧ stats.newly.val = 3 ∧
      (List.range 4).map (fun i => after.sent_outstanding.val.getD i false) = [false, false, true, false] ∧
      ready.send_fin_pending.val.getD 0 false = true := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact record empty fin 0#usize 1#usize 1#u64 5#u64 32#u64 (by decide) rfl rfl rfl rfl rfl
  · exact record first data 1#usize 2#usize 2#u64 10#u64 64#u64 (by decide) rfl rfl rfl rfl rfl
  · exact record second data 2#usize 3#usize 3#u64 45#u64 96#u64 (by decide) rfl rfl rfl rfl rfl
  · exact record third data 3#usize 4#usize 4#u64 50#u64 128#u64 (by decide) rfl rfl rfl rfl rfl
  have decoded : fourth.read_ack_frame streams ack 0#usize false tally =
      ok (.Ok ⟨4#usize, 3#u64, 0#u64, some 50#u64⟩, noted, streams, lossSummary) := by
    obtain ⟨fresh, freshRun, freshEq⟩ := TableProofs.ok_of_spec
      (QuicPacketAckRecovery.unacknowledged_sent_at_spec fourth 3#u64 fourthRing)
    have freshExact : fresh = some 50#u64 := by
      simpa [QuicPacketAckRecovery.unacknowledged, QuicPacketAckRecovery.sentAt,
        QuicPacketAckRecovery.physicalSlot, QuicShapeProofs.ackSlot, fourth, third, second, first, added, empty,
        Array.set_val_eq, Array.repeat_val, List.getD] using freshEq
    rw [freshExact] at freshRun
    unfold PacketSpace.read_ack_frame
    have preflight : validate_ack_ranges ack 4#usize 3#u64 0#u64 = ok (some 4#usize) := by
      unfold validate_ack_ranges
      rw [validate_ack_ranges_loop.eq_1]
      simp (config := { decide := true }) only [↓reduceIte]
    simp (config := { decide := true, autoUnfold := true }) only [bind_ok,
      readOctet 0#usize 1#usize 3#u8 3#u64 (by decide) rfl (by decide) rfl rfl,
      readOctet 1#usize 2#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl,
      readOctet 2#usize 3#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl,
      readOctet 3#usize 4#usize 0#u8 0#u64 (by decide) rfl (by decide) rfl rfl,
      subU64 3#u64 0#u64 3#u64 (by decide) rfl, ↓reduceIte, skip_ecn,
      preflight, rangesRead, finsRead, freshRun,
      show marked.note_largest_acked 3#u64 = ok noted by rfl]
  have ran := detect_lost_spec noted streams now delay lossSummary
    fourthRing (by change 8 ≤ U64.max; scalar_tac) (by change 3 ≤ U64.max; scalar_tac)
  simp (config := { autoUnfold := true }) only [decoded, bind_ok]
  rw [ran, bind_ok]
  refine ⟨(reference noted streams now delay lossSummary).1,
    (reference noted streams now delay lossSummary).2.1,
    (reference noted streams now delay lossSummary).2.2, rfl, ?_⟩
  have finBit : streams.send_fin_acknowledged.val[0]'(by simp) = false := by
    simpa [List.getD] using finUnacknowledged
  simp [reference, scanEnd, scanPrefix, scanOne, slotAt, slot, physicalSlot, scanOutstanding,
    lostRow, visit, retryFin, QuicPacketTimers.lossCandidate, clockWord,
    noted, marked, fourth, third, second, first, added, empty, lossSummary, markedSummary, tally,
    now, delay, fin, data, finBit, U64.max_eq, Array.set_val_eq, Array.repeat_val,
    UScalar.ofNatCore_val_eq, List.getD]
  rfl

#print axioms loss_after_ack_run

/-- The translated connection constructor supplies the packet and FIN state
needed for the decoded recovery witness. -/
theorem initialized_loss_run :
    ∃ initial after ready stats,
      Connection.new QuicPacketTransitions.crypto QuicPacketTransitions.config
        QuicPacketTransitions.key QuicPacketTransitions.iv QuicPacketTransitions.key QuicPacketTransitions.iv =
        ok (some initial) ∧
      initial.application.record_packet 5#u64 32#u64 fin = ok (0#u64, first) ∧
      first.record_packet 10#u64 32#u64 data = ok (1#u64, second) ∧
      second.record_packet 45#u64 32#u64 data = ok (2#u64, third) ∧
      third.record_packet 50#u64 32#u64 data = ok (3#u64, fourth) ∧
      (do
        let (out, marked, ready, stats) ← fourth.read_ack_frame initial.streams ack 0#usize false tally
        match out with
        | .Err error => ok (core.result.Result.Err error, marked, ready, stats)
        | .Ok read =>
          let (after, ready, stats) ← marked.detect_lost ready now delay stats
          ok (core.result.Result.Ok read.end, after, ready, stats)) =
        ok (.Ok 4#usize, after, ready, stats) ∧
      after.in_flight.val = 32 ∧ after.loss_time_ms = some 85#u64 ∧
      stats.acked.val = 1 ∧ stats.lost.val = 2 ∧ stats.visited.val = 8 ∧
      stats.acked_eliciting.val = 1 ∧ stats.newly.val = 3 ∧
      (List.range 4).map (fun i => after.sent_outstanding.val.getD i false) = [false, false, true, false] ∧
      ready.send_fin_pending.val.getD 0 false = true := by
  obtain ⟨initial, started, _, _, _, initialSpace, initialFin, _⟩ :=
    QuicPacketTransitions.confirmed_constructor_run
  obtain ⟨emptySpace, sentFirst, sentSecond, sentThird, sentFourth, after, ready, stats, observed⟩ :=
    loss_after_ack_run initial.streams initialFin
  have initialEmpty := Result.ok_injective (initialSpace.symm.trans emptySpace)
  exact ⟨initial, after, ready, stats, started, by simpa only [initialEmpty] using sentFirst, sentSecond, sentThird,
    sentFourth, observed⟩

#print axioms initialized_loss_run

end QuicPacketLoss.Witness
