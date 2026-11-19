module

public import QuicShapeProofs
import QuicPacketAckRecovery
import Table

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape

namespace QuicAckSyntax

/-- Recording the largest observed ACK changes only the observation fields. -/
theorem note_largest_acked_spec (space : PacketSpace) (largest : U64) :
    space.note_largest_acked largest ⦃ after =>
      after = { space with acked_any := true, largest_acked :=
        if space.acked_any && decide (largest ≤ space.largest_acked) then space.largest_acked
        else largest } ⦄ := by
  unfold PacketSpace.note_largest_acked
  split
  · rename_i acked
    split
    · rename_i higher
      simp [acked, not_le_of_gt higher]
    · rename_i lower
      simp [acked, le_of_not_gt lower]
      cases space
      simp_all
  · rename_i fresh
    simp [Bool.eq_false_iff.mpr fresh]

/-- A FIN-bearing sent record refers to a valid stream slot. -/
def FinRowsFit (space : PacketSpace) : Prop :=
  ∀ pos, pos < space.len.val →
    let row := (space.head.val + pos) % 128
    space.sent_fin.val.getD row false = true →
    (space.sent_stream.val.getD row 0#u64).val < 16

/-- A retained packet at this position acknowledges the stream's FIN. -/
def FinAt (space : PacketSpace) (pos stream : Nat) : Prop :=
  let row := (space.head.val + pos) % 128
  space.sent_fin.val.getD row false = true ∧
    space.sent_acknowledged.val.getD row false = true ∧
    stream = (space.sent_stream.val.getD row 0#u64).val

structure FinsSettled (after before : Streams) (settled : Nat → Prop) : Prop where
  frame : after = { before with
    send_fin_pending := after.send_fin_pending,
    send_fin_acknowledged := after.send_fin_acknowledged }
  acknowledged : ∀ i, i < 16 →
    (after.send_fin_acknowledged.val.getD i false = true ↔
      before.send_fin_acknowledged.val.getD i false = true ∨ settled i)
  pending : ∀ i, i < 16 →
    (after.send_fin_pending.val.getD i false = true ↔
      before.send_fin_pending.val.getD i false = true ∧ ¬ settled i)

private theorem FinsSettled.empty (streams : Streams) {settled : Nat → Prop}
    (absent : ∀ i, ¬ settled i) : FinsSettled streams streams settled := by
  refine ⟨by cases streams; rfl, ?_, ?_⟩ <;> intro i _ <;> simp [absent i]

private theorem FinsSettled.join {a b c : Streams} {p q r : Nat → Prop}
    (recent : FinsSettled a b q) (earlier : FinsSettled b c p)
    (exactTargets : ∀ i, (p i ∨ q i) ↔ r i) : FinsSettled a c r := by
  refine ⟨?_, ?_, ?_⟩
  · have same := recent.frame
    rw [earlier.frame] at same
    exact same
  · intro i hi
    rw [recent.acknowledged i hi, earlier.acknowledged i hi, or_assoc, exactTargets]
  · intro i hi
    rw [recent.pending i hi, earlier.pending i hi, ← exactTargets, not_or, and_assoc]

private theorem acknowledge_fin_spec (streams : Streams) (row : Usize) (inside : row.val < 16) :
    streams.acknowledge_fin row ⦃ after => FinsSettled after streams (· = row.val) ⦄ := by
  unfold Streams.acknowledge_fin
  step as ⟨acked, eqAck⟩
  step as ⟨pending, eqPending⟩
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    rw [eqAck, QuicShapeProofs.array_getD_set _ _ _ hi]
    by_cases selected : i = row.val <;> simp [selected]
  · intro i hi
    rw [eqPending, QuicShapeProofs.array_getD_set _ _ _ hi]
    by_cases selected : i = row.val <;> simp [selected]

private theorem read_sent_row {T : Type} (a : Array T 128#usize) (row : Usize) (fallback : T)
    (inside : row.val < 128) :
    a.index_usize row ⦃ value => value = a.val.getD row.val fallback ⦄ := by
  step as ⟨value, exactValue⟩
  rw [List.getD, List.getElem?_eq_getElem (by simpa using inside), ← exactValue]
  rfl

/-- The translated loss guard tests the packet and time thresholds exactly.
The loss walk checks flight and order before calling it. -/
theorem lost_by_spec (space : PacketSpace) (row : Usize) (number now delay : U64)
    (inside : row.val < 128) (numberFits : number.val < 2 ^ 62) :
    space.lost_by row number now delay ⦃ lost => lost = true ↔
      number.val + 3 ≤ space.largest_acked.val ∨
        (space.sent_time.val.getD row.val 0#u64).val + delay.val ≤ now.val ⦄ := by
  unfold PacketSpace.lost_by
  step as ⟨following, numbered⟩
  split
  · rename_i later
    have threshold : number.val + 3 ≤ space.largest_acked.val := by scalar_tac
    simp [threshold]
  · rename_i notLater
    have threshold : ¬ number.val + 3 ≤ space.largest_acked.val := by scalar_tac
    split
    · rename_i tooSoon
      have early : now.val < delay.val := by scalar_tac
      simp [threshold]
      omega
    · rename_i enough
      step with read_sent_row space.sent_time row 0#u64 inside as ⟨time, read⟩
      step as ⟨sentBy, subtracted⟩
      simp only [decide_eq_true_eq, threshold, false_or, ← read]
      scalar_tac

/-- An ACK through the first retained number can start no time-threshold
wait and declare no tracked packet lost. -/
theorem detect_lost_at_floor (space : PacketSpace) (streams : Streams) (now delay : U64)
    (summary : Summary) (noEarlier : space.largest_acked ≤ space.base) :
    space.detect_lost streams now delay summary =
      ok ({ space with loss_time_ms := none }, streams, summary) := by
  unfold PacketSpace.detect_lost
  by_cases acked : space.acked_any = true
  · rw [ite_eq_left acked, PacketSpace.detect_lost_loop.eq_1]
    by_cases nonempty : (0#usize : Usize) < space.len
    · have cast : UScalar.cast .U64 (0#usize : Usize) = 0#u64 := by
        apply UScalar.eq_of_val_eq
        simp [UScalar.cast_val_eq]
      obtain ⟨number, plus, value⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := space.base) (y := 0#u64) (by scalar_tac))
      have base : number = space.base := UScalar.eq_of_val_eq (by scalar_tac)
      simp only [ite_eq_left nonempty, lift, bind_ok, cast, plus, base, ite_eq_left noEarlier]
      rfl
    · simp only [ite_eq_right nonempty, bind_ok]
      rfl
  · rw [ite_eq_right acked]

private theorem acknowledge_fins_loop_spec (space : PacketSpace) (streams : Streams)
    (summary : Summary) (pos : Usize) (ring : QuicShapeProofs.Ring space) (rows : FinRowsFit space)
    (inside : pos.val ≤ space.len.val) (budget : summary.visited.val + space.len.val - pos.val ≤ U64.max) :
    PacketSpace.acknowledge_fins_loop space.head space.len space.sent_stream space.sent_fin
      space.sent_acknowledged streams summary pos ⦃ r =>
      FinsSettled r.1 streams (fun stream => ∃ i, pos.val ≤ i ∧ i < space.len.val ∧ FinAt space i stream) ∧
      r.2 = { summary with visited := r.2.visited } ∧
      r.2.visited.val = summary.visited.val + (space.len.val - pos.val) ⦄ := by
  generalize hfuel : space.len.val - pos.val = fuel
  induction fuel using Nat.strong_induction_on generalizing streams summary pos with
  | _ fuel ih =>
    unfold PacketSpace.acknowledge_fins_loop
    by_cases more : pos < space.len
    · rw [ite_eq_left more]
      have current : pos.val < space.len.val := by scalar_tac
      have cap := ring.1
      have head := ring.2.1
      step as ⟨index, indexEq⟩
      rw [SENT_SLOTS]
      step as ⟨row, rowEq⟩
      have rowAt : row.val = (space.head.val + pos.val) % 128 := by scalar_tac
      have rowFits : row.val < 128 := by omega
      step with read_sent_row space.sent_fin row false rowFits as ⟨fin, isFin⟩
      step with read_sent_row space.sent_acknowledged row false rowFits as ⟨ack, isAck⟩
      rw [rowAt] at isFin isAck
      have update : (if fin && ack then do
          let stream ← space.sent_stream.index_usize row
          let slot ← lift (UScalar.cast .Usize stream)
          streams.acknowledge_fin slot
        else ok streams) ⦃ after => FinsSettled after streams (FinAt space pos.val) ⦄ := by
        change _ ⦃ after => FinsSettled after streams (fun stream => FinAt space pos.val stream) ⦄
        simp only [FinAt, ← isFin, ← isAck]
        split
        · rename_i hasFin
          obtain ⟨finTrue, ackTrue⟩ := Bool.and_eq_true_iff.mp hasFin
          step with read_sent_row space.sent_stream row 0#u64 rowFits as ⟨stream, streamId⟩
          rw [rowAt] at streamId
          have limit := rows pos.val current (isFin ▸ finTrue)
          rw [← streamId] at limit
          have cast : (UScalar.cast .Usize stream).val = stream.val := by
            simp only [UScalar.cast_val_eq]
            apply Nat.mod_eq_of_lt
            rcases System.Platform.numBits_eq with width | width <;>
              simp only [UScalarTy.numBits, width] <;> omega
          simp only [lift, bind_ok]
          apply WP.spec_mono (acknowledge_fin_spec streams (UScalar.cast .Usize stream) (by omega))
          intro after settled
          rw [cast] at settled
          simpa only [finTrue, ackTrue, ← streamId, true_and] using settled
        · rename_i unchanged
          simp only [WP.spec_ok]
          apply FinsSettled.empty
          intro i claim
          exact unchanged (Bool.and_eq_true_iff.mpr ⟨claim.1, claim.2.1⟩)
      step with update as ⟨streams', marked⟩
      have visitFits : summary.visited.val + (1#u64 : U64).val ≤ U64.max := by
        change summary.visited.val + 1 ≤ U64.max
        omega
      step with U64.add_spec visitFits as ⟨visits, counted⟩
      step as ⟨next, nextEq⟩
      apply WP.spec_mono (ih (space.len.val - next.val) (by omega) streams'
        { summary with visited := visits } next (by omega) (by simp; omega) rfl)
      intro r ⟨rest, framed, visited⟩
      refine ⟨rest.join marked ?_, framed, ?_⟩
      · intro i
        constructor
        · rintro (this | ⟨j, fromNext, bound, hit⟩)
          · exact ⟨pos.val, le_rfl, current, this⟩
          · exact ⟨j, by omega, bound, hit⟩
        · rintro ⟨j, fromHere, bound, hit⟩
          by_cases same : j = pos.val
          · exact Or.inl (same ▸ hit)
          · exact Or.inr ⟨j, by omega, bound, hit⟩
      · change r.2.visited.val = visits.val + (space.len.val - next.val) at visited
        omega
    · rw [ite_eq_right more]
      have atEnd : pos.val = space.len.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨FinsSettled.empty streams ?_, trivial, by omega⟩
      rintro i ⟨j, start, bound, _⟩
      omega

/-- The translated FIN pass clears pending and sets acknowledged for each
stream whose retained FIN was acknowledged. It touches no other stream fields
and counts exactly the inspected rows. The caller supplies ring invariants. -/
theorem acknowledge_fins_spec (space : PacketSpace) (streams : Streams) (summary : Summary)
    (ring : QuicShapeProofs.Ring space) (rows : FinRowsFit space)
    (counted : space.fin_packets = 0#usize → ∀ i, i < space.len.val → ∀ stream, ¬ FinAt space i stream)
    (budget : summary.visited.val + space.len.val ≤ U64.max) :
    space.acknowledge_fins streams summary ⦃ r =>
      FinsSettled r.1 streams (fun stream => ∃ i, i < space.len.val ∧ FinAt space i stream) ∧
      r.2 = { summary with visited := r.2.visited } ∧
      r.2.visited.val = summary.visited.val + (if space.fin_packets = 0#usize then 0 else space.len.val) ⦄ := by
  unfold PacketSpace.acknowledge_fins
  split
  · rename_i noFin
    simp only [WP.spec_ok, Nat.add_zero]
    refine ⟨FinsSettled.empty streams ?_, trivial, trivial⟩
    rintro stream ⟨i, within, hit⟩
    exact counted noFin i within stream hit
  · rename_i hasFin
    apply WP.spec_mono (acknowledge_fins_loop_spec space streams summary 0#usize ring rows
      (by simp) (by simpa using budget))
    intro r ⟨settled, framed, visited⟩
    have zero : (0#usize : Usize).val = 0 := rfl
    exact ⟨by simpa only [zero, Nat.zero_le, true_and] using settled, framed,
      by simpa [hasFin] using visited⟩

private theorem uniqueField {a b : U64} {x y : Usize}
    (equal : ok (some (a, x)) = ok (some (b, y))) : a = b ∧ x = y := by
  simpa only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] using equal

/-- This validation walk always returns normally. It accepts exactly the
well-formed range sequence and returns its end; a refusal excludes every
decode of that sequence at the supplied position. -/
theorem validate_ack_ranges_spec (payload : Slice U8) (start : Usize) (low count : U64)
    (inside : start.val ≤ payload.length) :
    validate_ack_ranges payload start low count ⦃ result =>
      (∀ stop, result = some stop ↔ Ranges payload start low.val count.val stop) ∧
      (∀ stop, result = some stop → start.val + 2 * count.val ≤ stop.val ∧
        stop.val ≤ payload.length) ⦄ := by
  unfold validate_ack_ranges
  generalize hCount : count.val = fuel
  induction fuel generalizing start low count with
  | zero =>
    have empty : count = 0#u64 := UScalar.eq_of_val_eq hCount
    subst count
    rw [validate_ack_ranges_loop.eq_1, ite_eq_right (by decide)]
    simp only [WP.spec_ok, Ranges, Option.some.injEq]
    refine ⟨fun stop => eq_comm, ?_⟩
    intro stop eq
    subst stop
    exact ⟨by simp, inside⟩
  | succ n ih =>
    have positive : (0#u64 : U64) < count := by scalar_tac
    rw [validate_ack_ranges_loop.eq_1, ite_eq_left positive]
    obtain ⟨gapResult, gapRead, gapSpec⟩ :=
      TableProofs.ok_of_spec (QuicShapeProofs.read_varint_spec payload start)
    rw [gapRead, bind_ok]
    cases gapResult with
    | none => simp [Ranges, gapRead]
    | some pair =>
      obtain ⟨gap, afterGap⟩ := pair
      obtain ⟨gapAdvances, _, _, gapBound⟩ := gapSpec _ _ rfl
      obtain ⟨lengthResult, lengthRead, lengthSpec⟩ :=
        TableProofs.ok_of_spec (QuicShapeProofs.read_varint_spec payload afterGap)
      have exactLength : read_varint payload afterGap ⦃ result => result = lengthResult ⦄ := by
        simp [lengthRead]
      step with exactLength as ⟨decoded, decode⟩
      subst decoded
      cases lengthResult with
      | none => simp [Ranges, gapRead, lengthRead]
      | some pair =>
        obtain ⟨length, afterLength⟩ := pair
        obtain ⟨lengthAdvances, afterInside, _, _⟩ := lengthSpec _ _ rfl
        step as ⟨gapWidth, hGapWidth⟩
        by_cases enough : gap.val + 2 ≤ low.val
        · have noUnderflow : ¬ low < gapWidth := by scalar_tac
          rw [ite_eq_right noUnderflow]
          step as ⟨afterSkip, hAfterSkip, _⟩
          step as ⟨high, hHigh, _⟩
          by_cases fits : length.val ≤ low.val - gap.val - 2
          · have noUnderflow : ¬ high < length := by scalar_tac
            rw [ite_eq_right noUnderflow]
            step as ⟨nextLow, hNextLow, _⟩
            step as ⟨remaining, hRemaining, _⟩
            have nextValue : nextLow.val = low.val - gap.val - 2 - length.val := by omega
            have rest : remaining.val = n := by omega
            apply WP.spec_mono (ih afterLength nextLow remaining afterInside rest)
            intro result ⟨exactResult, consumed⟩
            constructor
            · intro stop
              rw [exactResult, nextValue, Ranges]
              constructor
              · intro tail
                exact ⟨gap, length, afterGap, afterLength, gapRead, lengthRead, enough, fits, tail⟩
              · rintro ⟨g, l, gEnd, lEnd, gRead, lRead, _, _, tail⟩
                obtain ⟨rfl, rfl⟩ := uniqueField (gapRead.symm.trans gRead)
                obtain ⟨rfl, rfl⟩ := uniqueField (lengthRead.symm.trans lRead)
                exact tail
            · intro stop taken
              obtain ⟨minEnd, cap⟩ := consumed stop taken
              exact ⟨by omega, cap⟩
          · have underflow : high < length := by scalar_tac
            rw [ite_eq_left underflow]
            have invalid : ∀ stop, ¬ Ranges payload start low.val (n + 1) stop := by
              intro stop
              rw [Ranges]
              rintro ⟨g, l, gEnd, lEnd, gRead, lRead, _, lengths, _⟩
              obtain ⟨rfl, rfl⟩ := uniqueField (gapRead.symm.trans gRead)
              obtain ⟨rfl, rfl⟩ := uniqueField (lengthRead.symm.trans lRead)
              exact fits lengths
            simp [invalid]
        · have underflow : low < gapWidth := by scalar_tac
          rw [ite_eq_left underflow]
          have invalid : ∀ stop, ¬ Ranges payload start low.val (n + 1) stop := by
            intro stop
            rw [Ranges]
            rintro ⟨g, l, gEnd, lEnd, gRead, _, gaps, _, _⟩
            obtain ⟨rfl, rfl⟩ := uniqueField (gapRead.symm.trans gRead)
            exact enough gaps
          simp [invalid]

/-- RFC 9000 section 19.3.2. An ACK_ECN tail carries ECT(0), ECT(1) and
CE counts in that order. An ordinary ACK has no ECN fields. -/
def EcnTail (payload : Slice U8) (start : Usize) (ecn : Bool) (stop : Usize) : Prop :=
  if ecn then
    ∃ (ect0 ect1 ce : U64) (afterEct0 afterEct1 : Usize),
      read_varint payload start = ok (some (ect0, afterEct0)) ∧
      read_varint payload afterEct0 = ok (some (ect1, afterEct1)) ∧
      read_varint payload afterEct1 = ok (some (ce, stop))
  else stop = start

/-- Skipping the counters accepts precisely a complete ECN tail and
advances by between three and twenty-four octets when the counters exist. -/
theorem skip_ecn_spec (payload : Slice U8) (start : Usize) (ecn : Bool)
    (inside : start.val ≤ payload.length) :
    skip_ecn payload start ecn ⦃ result =>
      (∀ stop, result = some stop ↔ EcnTail payload start ecn stop) ∧
      (∀ stop, result = some stop → stop.val ≤ payload.length ∧
        (ecn = true → start.val + 3 ≤ stop.val ∧ stop.val ≤ start.val + 24)) ⦄ := by
  unfold skip_ecn
  cases ecn with
  | false =>
    rw [ite_eq_right (show ¬ false = true by decide), WP.spec_ok]
    refine ⟨fun stop => ?_, ?_⟩
    · change some start = some stop ↔ stop = start
      rw [Option.some.injEq]
      exact eq_comm
    · intro stop equal
      cases equal
      exact ⟨inside, fun h => by cases h⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨field0, read0, spec0⟩ := TableProofs.ok_of_spec
      (QuicShapeProofs.read_varint_spec payload start)
    rw [read0, bind_ok]
    cases field0 with
    | none => simp [EcnTail, read0]
    | some field0 =>
      obtain ⟨ect0, afterEct0⟩ := field0
      obtain ⟨field1, read1, spec1⟩ := TableProofs.ok_of_spec
        (QuicShapeProofs.read_varint_spec payload afterEct0)
      simp (config := { autoUnfold := true }) only [read1, bind_ok]
      cases field1 with
      | none => simp [EcnTail, read0, read1]
      | some field1 =>
        obtain ⟨ect1, afterEct1⟩ := field1
        obtain ⟨fieldCe, readCe, specCe⟩ := TableProofs.ok_of_spec
          (QuicShapeProofs.read_varint_spec payload afterEct1)
        simp (config := { autoUnfold := true }) only [readCe, bind_ok]
        cases fieldCe with
        | none => simp [EcnTail, read0, read1, readCe]
        | some fieldCe =>
          obtain ⟨ce, endCe⟩ := fieldCe
          simp only [WP.spec_ok, Option.some.injEq]
          constructor
          · intro stop
            simp [EcnTail, read0, read1, readCe]
          · rintro stop rfl
            obtain ⟨advance0, _, width0, _⟩ := spec0 _ _ rfl
            obtain ⟨advance1, _, width1, _⟩ := spec1 _ _ rfl
            obtain ⟨advanceCe, endInside, widthCe, _⟩ := specCe _ _ rfl
            exact ⟨endInside, fun _ => ⟨by omega, by omega⟩⟩

structure Prefix (payload : Slice U8) (start : Usize) where
  largest : U64
  delay : U64
  count : U64
  first : U64
  afterLargest : Usize
  afterDelay : Usize
  afterCount : Usize
  afterFirst : Usize
  largestRead : read_varint payload start = ok (some (largest, afterLargest))
  delayRead : read_varint payload afterLargest = ok (some (delay, afterDelay))
  countRead : read_varint payload afterDelay = ok (some (count, afterCount))
  firstRead : read_varint payload afterCount = ok (some (first, afterFirst))

private theorem Prefix.first_inside {payload : Slice U8} {start : Usize}
    (fields : Prefix payload start) : fields.afterFirst.val ≤ payload.length := by
  obtain ⟨firstResult, readFirst, firstSpec⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.read_varint_spec payload fields.afterCount)
  have firstRead : firstResult = some (fields.first, fields.afterFirst) := by
    simpa only [Result.ok.injEq] using readFirst.symm.trans fields.firstRead
  exact (firstSpec _ _ firstRead).2.1

/-- If any of the four prefix varints is incomplete, no ACK range has
been applied and all three mutable arguments are returned unchanged. -/
theorem read_ack_rejects_incomplete_prefix (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (ecn : Bool) (summary : Summary)
    (incomplete : ¬ Nonempty (Prefix payload start)) :
    space.read_ack_frame streams payload start ecn summary =
      ok (.Err .FrameEncoding, space, streams, summary) := by
  unfold PacketSpace.read_ack_frame
  obtain ⟨largestField, largestRead, _⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.read_varint_spec payload start)
  rw [largestRead, bind_ok]
  rcases largestField with _ | ⟨largest, afterLargest⟩
  · rfl
  obtain ⟨delayField, delayRead, _⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.read_varint_spec payload afterLargest)
  simp (config := { autoUnfold := true }) only [delayRead, bind_ok]
  rcases delayField with _ | ⟨delay, afterDelay⟩
  · rfl
  obtain ⟨countField, countRead, _⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.read_varint_spec payload afterDelay)
  simp (config := { autoUnfold := true }) only [countRead, bind_ok]
  rcases countField with _ | ⟨count, afterCount⟩
  · rfl
  obtain ⟨firstField, firstRead, _⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.read_varint_spec payload afterCount)
  simp (config := { autoUnfold := true }) only [firstRead, bind_ok]
  rcases firstField with _ | ⟨first, afterFirst⟩
  · rfl
  exact False.elim (incomplete ⟨⟨largest, delay, count, first, afterLargest, afterDelay,
    afterCount, afterFirst, largestRead, delayRead, countRead, firstRead⟩⟩)

/-- A first range below packet zero is a frame encoding error. The
reader returns the whole packet space, streams and summary unchanged. -/
theorem read_ack_rejects_first_underflow (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (ecn : Bool) (summary : Summary)
    (fields : Prefix payload start) (underflow : fields.largest < fields.first) :
    space.read_ack_frame streams payload start ecn summary =
      ok (.Err .FrameEncoding, space, streams, summary) := by
  unfold PacketSpace.read_ack_frame
  simp (config := { autoUnfold := true }) only [fields.largestRead, fields.delayRead,
    fields.countRead, fields.firstRead, bind_ok, ite_eq_left underflow]

private theorem read_ack_frame_after_prefix (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (ecn : Bool) (summary : Summary)
    (fields : Prefix payload start) (low : U64)
    (sub : fields.largest - fields.first = ok low) (firstFits : fields.first ≤ fields.largest) :
    space.read_ack_frame streams payload start ecn summary = (do
      let rangeEnd ← validate_ack_ranges payload fields.afterFirst low fields.count
      match rangeEnd with
      | none => ok (.Err .FrameEncoding, space, streams, summary)
      | some rangeEnd =>
        let frameEnd ← skip_ecn payload rangeEnd ecn
        match frameEnd with
        | none => ok (.Err .FrameEncoding, space, streams, summary)
        | some frameEnd =>
          if fields.largest ≥ space.next then
            ok (.Err .ProtocolViolation, space, streams, summary)
          else
            let fresh ← space.unacknowledged_sent_at fields.largest
            let (out, marked, ackSummary) ←
              space.read_ranges payload fields.afterFirst low fields.largest fields.count summary
            match out with
            | .Ok _ =>
              let marked ← marked.note_largest_acked fields.largest
              let (streams, ackSummary) ← marked.acknowledge_fins streams ackSummary
              ok (.Ok ⟨frameEnd, fields.largest, fields.delay, fresh⟩, marked, streams, ackSummary)
            | .Err error => ok (.Err error, marked, streams, ackSummary)) := by
  unfold PacketSpace.read_ack_frame
  simp (config := { autoUnfold := true }) only [fields.largestRead, fields.delayRead,
    fields.countRead, fields.firstRead, bind_ok,
    ite_eq_right (show ¬ fields.largest < fields.first by scalar_tac), sub]
  rfl

/-- With a fitting first range but malformed additional ranges, the reader
reports a frame encoding error and preserves every mutable argument. -/
theorem read_ack_rejects_bad_ranges (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (ecn : Bool) (summary : Summary)
    (fields : Prefix payload start)
    (firstFits : fields.first ≤ fields.largest)
    (invalid : ∀ stop, ¬ Ranges payload fields.afterFirst
      (fields.largest.val - fields.first.val) fields.count.val stop) :
    space.read_ack_frame streams payload start ecn summary =
      ok (.Err .FrameEncoding, space, streams, summary) := by
  obtain ⟨low, sub, value, _⟩ := TableProofs.ok_of_spec (U64.sub_spec firstFits)
  obtain ⟨result, ran, exactResult, _⟩ := TableProofs.ok_of_spec
    (validate_ack_ranges_spec payload fields.afterFirst low fields.count fields.first_inside)
  have noneResult : result = none := by
    cases result with
    | none => rfl
    | some stop =>
      exact False.elim (invalid stop (by simpa only [value] using (exactResult stop).mp rfl))
  rw [read_ack_frame_after_prefix space streams payload start ecn summary
    fields low sub firstFits, ran, noneResult, bind_ok]

/-- An otherwise valid ACK_ECN with a truncated count tail is rejected
before the packet space, stream FIN state or frame summary can change. -/
theorem read_ack_rejects_bad_ecn (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (summary : Summary)
    (fields : Prefix payload start) (rangeEnd : Usize)
    (firstFits : fields.first ≤ fields.largest)
    (ranges : Ranges payload fields.afterFirst
      (fields.largest.val - fields.first.val) fields.count.val rangeEnd)
    (invalid : ∀ stop, ¬ EcnTail payload rangeEnd true stop) :
    space.read_ack_frame streams payload start true summary =
      ok (.Err .FrameEncoding, space, streams, summary) := by
  obtain ⟨low, sub, value, _⟩ := TableProofs.ok_of_spec (U64.sub_spec firstFits)
  obtain ⟨rangeResult, rangeRan, exactRanges, rangeBounds⟩ := TableProofs.ok_of_spec
    (validate_ack_ranges_spec payload fields.afterFirst low fields.count fields.first_inside)
  have parsed := (exactRanges rangeEnd).mpr (by simpa only [value] using ranges)
  obtain ⟨ecnResult, ecnRan, exactEcn, _⟩ := TableProofs.ok_of_spec
    (skip_ecn_spec payload rangeEnd true (rangeBounds _ parsed).2)
  have missing : ecnResult = none := by
    cases ecnResult with
    | none => rfl
    | some stop => exact False.elim (invalid stop ((exactEcn stop).mp rfl))
  simp (config := { autoUnfold := true }) only [read_ack_frame_after_prefix space streams payload start true summary
    fields low sub firstFits, rangeRan, parsed, bind_ok, ecnRan, missing, bind_ok]

private theorem preflight_valid (payload : Slice U8) (start rangeEnd frameEnd : Usize)
    (low count : U64) (ecn : Bool) (inside : start.val ≤ payload.length)
    (ranges : Ranges payload start low.val count.val rangeEnd)
    (ecnTail : EcnTail payload rangeEnd ecn frameEnd) :
    validate_ack_ranges payload start low count = ok (some rangeEnd) ∧
      skip_ecn payload rangeEnd ecn = ok (some frameEnd) := by
  obtain ⟨_, rangeRan, exactRanges, rangeBounds⟩ := TableProofs.ok_of_spec
    (validate_ack_ranges_spec payload start low count inside)
  have parsed := (exactRanges rangeEnd).mpr ranges
  obtain ⟨_, ecnRan, exactEcn, _⟩ := TableProofs.ok_of_spec
    (skip_ecn_spec payload rangeEnd ecn (rangeBounds _ parsed).2)
  exact ⟨by rw [rangeRan, parsed], by rw [ecnRan, (exactEcn frameEnd).mpr ecnTail]⟩

/-- A syntactically valid ACK for a packet beyond the last issued number
returns a protocol violation without applying any range. -/
theorem read_ack_rejects_unsent (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (ecn : Bool) (summary : Summary)
    (fields : Prefix payload start) (rangeEnd frameEnd : Usize)
    (firstFits : fields.first ≤ fields.largest) (unsent : space.next ≤ fields.largest)
    (ranges : Ranges payload fields.afterFirst
      (fields.largest.val - fields.first.val) fields.count.val rangeEnd)
    (ecnTail : EcnTail payload rangeEnd ecn frameEnd) :
    space.read_ack_frame streams payload start ecn summary =
      ok (.Err .ProtocolViolation, space, streams, summary) := by
  obtain ⟨low, sub, value, _⟩ := TableProofs.ok_of_spec (U64.sub_spec firstFits)
  obtain ⟨parsedRanges, parsedEcn⟩ := preflight_valid payload fields.afterFirst rangeEnd frameEnd
    low fields.count ecn fields.first_inside (by simpa only [value] using ranges) ecnTail
  simp (config := { autoUnfold := true }) only [read_ack_frame_after_prefix space streams payload start ecn summary
    fields low sub firstFits, parsedRanges, bind_ok, parsedEcn, ite_eq_left unsent]

/-- Reading a retained packet's send time succeeds under the ring invariants. -/
theorem unacknowledged_sent_at_total (space : PacketSpace) (number : U64)
    (ring : QuicShapeProofs.Ring space) :
    space.unacknowledged_sent_at number ⦃ _ => True ⦄ := by
  apply WP.spec_mono (QuicPacketAckRecovery.unacknowledged_sent_at_spec space number ring)
  intro _ _
  trivial

/-- Once the frame syntax and packet numbers are valid, the range mutation
pass returns the same cursor as validation. The FIN pass uses exactly the
wire ACK coverage on the retained ring. The decoded fields retain the
cursor after the ECN tail and the largest packet's fresh send time. -/
theorem read_ack_frame_after_validation (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (ecn : Bool) (summary : Summary)
    (fields : Prefix payload start) (rangeEnd frameEnd : Usize)
    (firstFits : fields.first ≤ fields.largest) (sent : fields.largest < space.next)
    (ranges : Ranges payload fields.afterFirst
      (fields.largest.val - fields.first.val) fields.count.val rangeEnd)
    (ecnTail : EcnTail payload rangeEnd ecn frameEnd) (ring : QuicShapeProofs.Ring space)
    (visitedFits : summary.visited.val + 256 ≤ U64.max)
    (ackedFits : summary.acked.val + 256 ≤ U64.max)
    (rangesFit : summary.ranges.val + 1 + (payload.length - fields.afterFirst.val) ≤ U64.max) :
    ∃ fresh marked ackSummary,
      space.unacknowledged_sent_at fields.largest = ok fresh ∧
      QuicShapeProofs.SameShape marked space ∧
      ackSummary.ranges.val = summary.ranges.val + 1 + fields.count.val ∧
      ackSummary.visited.val ≤ summary.visited.val + space.len.val ∧
      ackSummary.lost = summary.lost ∧
      (QuicShapeProofs.AckConsistent space → QuicShapeProofs.Marks marked space (fun n =>
        (fields.largest.val - fields.first.val ≤ n ∧ n ≤ fields.largest.val) ∨
          RangesCover payload fields.afterFirst (fields.largest.val - fields.first.val) n
            fields.count.val)) ∧
      space.read_ack_frame streams payload start ecn summary = (do
        let marked ← marked.note_largest_acked fields.largest
        let (streams, ackSummary) ← marked.acknowledge_fins streams ackSummary
        ok (.Ok ⟨frameEnd, fields.largest, fields.delay, fresh⟩, marked, streams, ackSummary)) := by
  obtain ⟨low, sub, value, _⟩ := TableProofs.ok_of_spec (U64.sub_spec firstFits)
  have rangeSyntax : Ranges payload fields.afterFirst low.val fields.count.val rangeEnd :=
    by simpa only [value] using ranges
  obtain ⟨parsedRanges, parsedEcn⟩ := preflight_valid payload fields.afterFirst rangeEnd frameEnd
    low fields.count ecn fields.first_inside rangeSyntax ecnTail
  obtain ⟨⟨result, marked, ackSummary⟩, applied, shape, visited, _, _, _, _, notLost, exactEnd, counted, marks, _⟩ :=
    TableProofs.ok_of_spec (QuicShapeProofs.read_ranges_refines space ring payload fields.afterFirst
      low fields.largest fields.count summary fields.first_inside (by omega)
      visitedFits ackedFits rangesFit)
  obtain ⟨fresh, freshRun, _⟩ := TableProofs.ok_of_spec
    (unacknowledged_sent_at_total space fields.largest ring)
  have appliedEnd := (exactEnd rangeEnd).mpr rangeSyntax
  refine ⟨fresh, marked, ackSummary, freshRun, shape, counted rangeEnd appliedEnd, ?_, notLost, ?_, ?_⟩
  · exact Nat.le_trans visited (Nat.add_le_add_left (QuicShapeProofs.below_le space _) _)
  · simpa only [value] using marks rangeEnd appliedEnd
  · change result = .Ok rangeEnd at appliedEnd
    simp (config := { autoUnfold := true }) only [read_ack_frame_after_prefix space streams payload start ecn summary
      fields low sub firstFits, parsedRanges, bind_ok, parsedEcn,
      ite_eq_right (show ¬ space.next ≤ fields.largest by scalar_tac), freshRun, applied, appliedEnd]

/-- A valid ACK frame supplies the loss walk with the exact wire ACK bits,
largest ACK, and FIN changes. All three translated passes succeed under
the sent-ring invariants and capacity for at most two visits per record. -/
theorem read_ack_frame_to_loss (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (ecn : Bool) (now delay : U64) (summary : Summary)
    (fields : Prefix payload start) (rangeEnd frameEnd : Usize)
    (firstFits : fields.first ≤ fields.largest) (sent : fields.largest < space.next)
    (ranges : Ranges payload fields.afterFirst
      (fields.largest.val - fields.first.val) fields.count.val rangeEnd)
    (ecnTail : EcnTail payload rangeEnd ecn frameEnd) (ring : QuicShapeProofs.Ring space)
    (consistent : QuicShapeProofs.AckConsistent space) (rows : FinRowsFit space)
    (emptyFin : space.fin_packets = 0#usize → ∀ i, i < space.len.val →
      space.sent_fin.val.getD ((space.head.val + i) % 128) false = false)
    (visitedFits : summary.visited.val + 256 ≤ U64.max)
    (ackedFits : summary.acked.val + 256 ≤ U64.max)
    (rangesFit : summary.ranges.val + 1 + (payload.length - fields.afterFirst.val) ≤ U64.max) :
    ∃ (marked noted : PacketSpace) (finStreams : Streams) (finSummary : Summary),
      QuicShapeProofs.Marks marked space (fun n =>
        (fields.largest.val - fields.first.val ≤ n ∧ n ≤ fields.largest.val) ∨
          RangesCover payload fields.afterFirst (fields.largest.val - fields.first.val) n
            fields.count.val) ∧
      noted = { marked with
        acked_any := true
        largest_acked := if space.acked_any && (decide (fields.largest ≤ space.largest_acked)) then
          space.largest_acked else fields.largest } ∧
      FinsSettled finStreams streams (fun stream => ∃ i, i < noted.len.val ∧ FinAt noted i stream) ∧
      finSummary.ranges.val = summary.ranges.val + 1 + fields.count.val ∧
      finSummary.visited.val ≤ summary.visited.val + 2 * space.len.val ∧
      finSummary.lost = summary.lost ∧
      (do
        let (out, marked, ready, stats) ← space.read_ack_frame streams payload start ecn summary
        match out with
        | .Err error => ok (core.result.Result.Err error, marked, ready, stats)
        | .Ok read =>
          let (after, ready, stats) ← marked.detect_lost ready now delay stats
          ok (core.result.Result.Ok read.end, after, ready, stats)) = (do
        let (space, streams, summary) ← noted.detect_lost finStreams now delay finSummary
        ok (core.result.Result.Ok frameEnd, space, streams, summary)) := by
  obtain ⟨fresh, marked, ackSummary, _, shape, counted, visited, notLost, exactMarks, prefixed⟩ :=
    read_ack_frame_after_validation space streams payload start ecn summary fields rangeEnd frameEnd
      firstFits sent ranges ecnTail ring visitedFits ackedFits rangesFit
  have marks := exactMarks consistent
  obtain ⟨noted, notedRun, notedExact⟩ := TableProofs.ok_of_spec (note_largest_acked_spec marked fields.largest)
  have notedState : noted = { marked with
      acked_any := true
      largest_acked := if space.acked_any && (decide (fields.largest ≤ space.largest_acked)) then
        space.largest_acked else fields.largest } := by
    have acked := congrArg PacketSpace.acked_any marks.frame
    have largest := congrArg PacketSpace.largest_acked marks.frame
    change marked.acked_any = space.acked_any at acked
    change marked.largest_acked = space.largest_acked at largest
    rwa [acked, largest] at notedExact
  have notedRing : QuicShapeProofs.Ring noted := by
    unfold QuicShapeProofs.Ring
    rw [notedState]
    exact shape.ring ring
  have notedRows : FinRowsFit noted := by
    rw [notedState, marks.frame]
    exact rows
  have notedEmpty (zero : noted.fin_packets = 0#usize) (i : Nat) (within : i < noted.len.val)
      (stream : Nat) : ¬ FinAt noted i stream := by
    rw [notedState, marks.frame] at zero within ⊢
    exact fun hit => by
      have bad : space.sent_fin.val.getD ((space.head.val + i) % 128) false = false :=
        emptyFin zero i within
      exact Bool.noConfusion (bad.symm.trans hit.1)
  have finBudget : ackSummary.visited.val + noted.len.val ≤ U64.max := by
    rw [notedState]
    change ackSummary.visited.val + marked.len.val ≤ U64.max
    rw [shape.1]
    have size := ring.1
    omega
  obtain ⟨⟨finStreams, finSummary⟩, finRun, settled, finFramed, finVisits⟩ := TableProofs.ok_of_spec
    (acknowledge_fins_spec noted streams ackSummary notedRing notedRows notedEmpty finBudget)
  change finSummary = { ackSummary with visited := finSummary.visited } at finFramed
  refine ⟨marked, noted, finStreams, finSummary, marks, notedState, settled, ?_, ?_, ?_, ?_⟩
  · rw [finFramed]
    exact counted
  · change finSummary.visited.val = ackSummary.visited.val +
      (if noted.fin_packets = 0#usize then 0 else noted.len.val) at finVisits
    have len : noted.len = space.len := by rw [notedState]; exact shape.1
    rw [len] at finVisits
    split at finVisits <;> omega
  · rw [finFramed]
    exact notLost
  · rw [prefixed, notedRun, bind_ok, finRun, bind_ok]
    simp (config := { autoUnfold := true }) only [bind_tc_ok]
    congr 1

/-- The translated frame dispatcher consumes the ACK tag and passes its
ECN flag to the reader. The peer CID state is carried through intact. -/
theorem read_frame_ack (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize)
    (walk : Walk) (payload : Slice U8) (tagAt bodyAt : Usize) (ecn : Bool) (context : AckContext)
    (tagRead : payload.index_usize tagAt = ok (if ecn then 3#u8 else 2#u8))
    (next : tagAt + 1#usize = ok bodyAt) :
    read_frame space streams peer link crypto walk payload tagAt context = (do
      let (out, space, streams, walk) ← read_ack_step space streams walk payload bodyAt ecn context
      ok (out, space, streams, peer, link, crypto, walk)) := by
  unfold read_frame
  rw [tagRead, bind_ok, next, bind_ok]
  cases ecn <;> simp (config := { decide := true })

/-- The public frame walk returns the original draft on refusal of the
first ACK frame. Both frame tags go through the same in-order loop. -/
theorem read_frames_first_ack_refusal (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize)
    (recovery : Recovery) (payload : Slice U8) (ecn : Bool) (context : AckContext)
    (inside : 0 < payload.length)
    (tagRead : payload.index_usize 0#usize = ok (if ecn then 3#u8 else 2#u8))
    (error : fictionet_engine_quic_shape.Error)
    (refused : space.read_ack_frame streams payload 1#usize ecn
      ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩ =
        ok (.Err error, space, streams, ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩)) :
    read_frames space streams peer link crypto recovery payload context =
      ok (.Err (.Close error), space, streams, peer, link, crypto, recovery) := by
  have entered : (0#usize : Usize) < Slice.len payload := by
    rw [UScalar.lt_equiv, Slice.len_val]
    exact inside
  obtain ⟨after, added, advance⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have next : (0#usize : Usize) + 1#usize = ok 1#usize :=
    (UScalar.eq_of_val_eq advance : after = 1#usize) ▸ added
  let walk : Walk :=
    ⟨recovery, ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩, Responses.Fit⟩
  have firstFrame := read_frame_ack space streams peer link crypto walk payload 0#usize 1#usize ecn
    context tagRead next
  simp (config := { autoUnfold := true }) only [read_ack_step, walk, refused, bind_ok] at firstFrame
  change read_frame space streams peer link crypto walk payload 0#usize context =
    ok (.Err error, space, streams, peer, link, crypto, walk) at firstFrame
  have draft : read_frames_in_order space streams peer link crypto walk payload context =
      ok (.Err error, space, streams, peer, link, crypto, walk) := by
    unfold read_frames_in_order
    rw [read_frames_in_order_loop.eq_1, ite_eq_left entered, firstFrame, bind_ok]
    rfl
  have nonempty : core.slice.Slice.is_empty payload = ok false := by
    simp [core.slice.Slice.is_empty, Nat.ne_of_gt inside]
  unfold read_frames
  rw [nonempty, bind_ok]
  dsimp only [walk] at draft
  cases ecn <;> simp (config := { autoUnfold := true, decide := true }) only [tagRead, bind_ok, Summary.new, ↓reduceIte] <;>
    rw [draft, bind_ok] <;> rfl

#print axioms validate_ack_ranges_spec
#print axioms note_largest_acked_spec
#print axioms acknowledge_fins_spec
#print axioms lost_by_spec
#print axioms detect_lost_at_floor
#print axioms skip_ecn_spec
#print axioms read_ack_rejects_incomplete_prefix
#print axioms read_ack_rejects_first_underflow
#print axioms read_ack_rejects_unsent
#print axioms read_ack_rejects_bad_ranges
#print axioms read_ack_rejects_bad_ecn
#print axioms read_ack_frame_after_validation
#print axioms read_ack_frame_to_loss
#print axioms read_frame_ack
#print axioms read_frames_first_ack_refusal

end QuicAckSyntax
