module

public import QuicAckSyntax
public import QuicPacketTimers
import Table
import QuicStreamSend

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape
open QuicShapeProofs (Ring)
open QuicPacketRecovery (getD_read)
open TableProofs (ok_of_spec)

namespace QuicPacketLoss

def clockWord (n : Nat) : U64 :=
  UScalar.ofNatCore (min n U64.max) (by scalar_tac)

private theorem clockWord_exact {n : Nat} (fits : n ≤ U64.max) : (clockWord n).val = n := by
  simp [clockWord, UScalar.ofNatCore_val_eq, Nat.min_eq_left fits]

private theorem clockWord_val (n : U64) : clockWord n.val = n :=
  UScalar.eq_of_val_eq (clockWord_exact (by scalar_tac))

def slot (n : Nat) (inside : n < 128) : Usize :=
  UScalar.ofNatCore n (by scalar_tac)

private theorem slot_val (n : Usize) (inside : n.val < 128) : slot n.val inside = n :=
  UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq _)

/-- A lost copy of a FIN makes the FIN eligible for repair while it is unacknowledged. -/
def retryFin (streams : Streams) (stream : Nat) : Streams :=
  if inside : stream < 16 then
    if streams.send_fin_acknowledged.val.getD stream false then streams
    else { streams with send_fin_pending := streams.send_fin_pending.set (slot stream (by omega)) true }
  else streams

theorem lose_fin_spec (streams : Streams) (row : Usize) (inside : row.val < 16) :
    streams.lose_fin row ⦃ after => after = retryFin streams row.val ⦄ := by
  unfold Streams.lose_fin retryFin
  rw [dite_eq_left inside, slot_val]
  step as ⟨acked, read⟩
  have value : streams.send_fin_acknowledged.val.getD row.val false = acked := by
    rw [List.getD, List.getElem?_eq_getElem (by simpa using inside), ← read]
    rfl
  rw [value]
  split
  · rw [WP.spec_ok]
  · step as ⟨pending, updated⟩
    simp [updated]

/-- Charge and metadata effects of declaring the given retained row lost. -/
def lostRow (s : PacketSpace) (streams : Streams) (row : Usize) : PacketSpace × Streams :=
  let charge := (s.sent_bytes.val.getD row.val 0#u64).val
  let owner := (s.sent_stream.val.getD row.val 0#u64).val
  ({ s with
      sent_outstanding := s.sent_outstanding.set row false
      in_flight := clockWord (s.in_flight.val - charge) },
    if s.sent_fin.val.getD row.val false then retryFin streams owner else streams)

theorem lose_spec (s : PacketSpace) (streams : Streams) (row : Usize) (inside : row.val < 128) :
    s.lose row streams ⦃ out => out = lostRow s streams row ⦄ := by
  unfold PacketSpace.lose lostRow
  step as ⟨outstanding, changed⟩
  step as ⟨charge, readCharge⟩
  have bytes := getD_read s.sent_bytes _ 0#u64 charge inside readCharge
  step with QuicShapeProofs.release_exact as ⟨t, framed, flight⟩
  have flightEq : t.in_flight = clockWord (s.in_flight.val - charge.val) := by
    apply UScalar.eq_of_val_eq
    have bounded := s.in_flight.hBounds
    change s.in_flight.val < 2 ^ 64 at bounded
    exact flight.trans (clockWord_exact (by rw [U64.max_eq]; omega)).symm
  rw [flightEq, changed] at framed
  rw [framed]
  step as ⟨owner, readOwner⟩
  have ownerEq := getD_read s.sent_stream _ 0#u64 owner inside readOwner
  have streamsCount : UScalar.cast .U64 16#usize = 16#u64 := by
    apply UScalar.eq_of_val_eq
    rw [QuicStreamSend.usize_u64]
    rfl
  simp only [STREAMS, lift, bind_ok, streamsCount, bytes, ownerEq]
  by_cases belongs : owner.val < 16
  · have inRange : owner < 16#u64 := by scalar_tac
    rw [ite_eq_left inRange]
    step as ⟨fin, readFin⟩
    rw [getD_read s.sent_fin _ false fin inside readFin]
    split
    · have ownerVal : (UScalar.cast .Usize owner).val = owner.val := by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        scalar_tac
      step with lose_fin_spec streams (UScalar.cast .Usize owner) (by omega)
        as ⟨finished, finEq⟩
      simp [finEq, ownerVal]
    · rw [WP.spec_ok]
  · have outside : ¬ owner < 16#u64 := by scalar_tac
    rw [ite_eq_right outside]
    simp [retryFin, belongs]

def physicalSlot (s : PacketSpace) (pos : Nat) : Nat := (s.head.val + pos) % 128

def slotAt (s : PacketSpace) (pos : Nat) : Usize :=
  slot (physicalSlot s pos) (Nat.mod_lt _ (by decide))

private theorem slotAt_value (s : PacketSpace) (pos : Nat) :
    (slotAt s pos).val = physicalSlot s pos := UScalar.ofNatCore_val_eq _

/-- Exactly the retained positions strictly below the largest acknowledged packet. -/
def scanEnd (s : PacketSpace) : Nat := min s.len.val (s.largest_acked.val - s.base.val)

private theorem scanEnd_before (s : PacketSpace) (pos : Nat) :
    pos < scanEnd s ↔ pos < s.len.val ∧ s.base.val + pos < s.largest_acked.val := by
  unfold scanEnd
  omega

def visit (summary : Summary) (n : Nat) : Summary :=
  { summary with visited := clockWord (summary.visited.val + n) }

/-- Scalar reference for the threshold and deadline effects of one outstanding row. -/
def scanOutstanding (now delay : U64) (number : Nat) (row : Usize)
    (s : PacketSpace) (streams : Streams) (summary : Summary) : PacketSpace × Streams × Summary :=
  if number + 3 ≤ s.largest_acked.val ∨
      (s.sent_time.val.getD row.val 0#u64).val + delay.val ≤ now.val then
    let (after, ready) := lostRow s streams row
    (after, ready, { summary with lost := clockWord (summary.lost.val + 1) })
  else
    ({ s with loss_time_ms := (QuicPacketTimers.lossCandidate s row.val delay).map clockWord },
      streams, summary)

def scanOne (now delay : U64) (pos : Nat)
    (s : PacketSpace) (streams : Streams) (summary : Summary) : PacketSpace × Streams × Summary :=
  let row := slotAt s pos
  let (after, ready, stats) :=
    if s.sent_outstanding.val.getD row.val false then
      scanOutstanding now delay (s.base.val + pos) row s streams summary
    else (s, streams, summary)
  (after, ready, visit stats 1)

/-- Visit the given prefix in increasing packet number order. -/
def scanPrefix (now delay : U64) : Nat → Nat → PacketSpace × Streams × Summary →
    PacketSpace × Streams × Summary
  | 0, _, state => state
  | fuel + 1, pos, (s, streams, summary) =>
    scanPrefix now delay fuel (pos + 1) (scanOne now delay pos s streams summary)

/-- The recovery scan starts with an empty deadline and needs an ACK observation. -/
def reference (s : PacketSpace) (streams : Streams) (now delay : U64) (summary : Summary) :
    PacketSpace × Streams × Summary :=
  let state := ({ s with loss_time_ms := none }, streams, summary)
  if s.acked_any then scanPrefix now delay (scanEnd s) 0 state else state

private theorem remember_exact (s : PacketSpace) (row : Usize) (delay : U64)
    (inside : row.val < 128) : s.remember_loss_time row delay ⦃ after =>
      after = { s with loss_time_ms := (QuicPacketTimers.lossCandidate s row.val delay).map clockWord } ⦄ := by
  apply WP.spec_mono (QuicPacketTimers.remember_loss_time_spec s row delay inside)
  intro after ⟨frame, deadline⟩
  have words := congrArg (Option.map clockWord) deadline
  have rebuilt : after.loss_time_ms = (QuicPacketTimers.lossCandidate s row.val delay).map clockWord := by
    rw [Option.map_map] at words
    have identity : clockWord ∘ (fun n : U64 => n.val) = id := funext clockWord_val
    simpa only [identity, Option.map_id, id_eq] using words
  rwa [← rebuilt]

private theorem scanOne_cursor (now delay : U64) (pos : Nat)
    (s : PacketSpace) (streams : Streams) (summary : Summary) :
    let after := (scanOne now delay pos s streams summary).1
    QuicShapeProofs.SameShape after s ∧ after.largest_acked = s.largest_acked := by
  by_cases outstanding : s.sent_outstanding.val.getD (slotAt s pos).val false = true
  · simp only [scanOne, outstanding, ↓reduceIte, scanOutstanding]
    split <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · simp only [scanOne, outstanding]
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem scanOne_counters (now delay : U64) (pos : Nat)
    (s : PacketSpace) (streams : Streams) (summary : Summary)
    (visits : summary.visited.val + 1 ≤ U64.max) :
    let stats := (scanOne now delay pos s streams summary).2.2
    stats.visited.val = summary.visited.val + 1 ∧ stats.lost.val ≤ summary.lost.val + 1 := by
  have visitCount : (visit summary 1).visited.val = summary.visited.val + 1 := clockWord_exact visits
  by_cases outstanding : s.sent_outstanding.val.getD (slotAt s pos).val false = true
  · simp only [scanOne, outstanding, ↓reduceIte, scanOutstanding]
    split
    · exact ⟨visitCount, by
        change (clockWord (summary.lost.val + 1)).val ≤ summary.lost.val + 1
        simp [clockWord, UScalar.ofNatCore_val_eq]⟩
    · exact ⟨visitCount, by simp [visit]⟩
  · simp only [scanOne, outstanding]
    exact ⟨visitCount, by simp [visit]⟩

private theorem scan_outstanding_spec (now delay number : U64) (row : Usize)
    (s : PacketSpace) (streams : Streams) (summary : Summary)
    (inside : row.val < 128) (numberFits : number.val < 2 ^ 62)
    (countFits : summary.lost.val + 1 ≤ U64.max) :
    (do
      let lost ← s.lost_by row number now delay
      if lost then
        let (after, ready) ← s.lose row streams
        let count ← summary.lost + 1#u64
        ok (after, ready, { summary with lost := count })
      else
        let after ← s.remember_loss_time row delay
        ok (after, streams, summary)) ⦃ out =>
          out = scanOutstanding now delay number.val row s streams summary ⦄ := by
  unfold scanOutstanding
  step with QuicAckSyntax.lost_by_spec s row number now delay inside numberFits as ⟨lost, eligible⟩
  split
  · rename_i triggered
    simp only [ite_eq_left (eligible.mp triggered)]
    step with lose_spec s streams row inside as ⟨after, ready, exactLoss⟩
    step with U64.add_spec (x := summary.lost) (y := 1#u64) countFits as ⟨count, hCount⟩
    have tally : count = clockWord (summary.lost.val + 1) :=
      UScalar.eq_of_val_eq (hCount.trans (clockWord_exact countFits).symm)
    rw [← exactLoss]
    simp [tally]
  · rename_i pending
    simp only [ite_eq_right (mt eligible.mpr pending)]
    step with remember_exact s row delay inside as ⟨after, exactDeadline⟩
    simp [exactDeadline]

private theorem visit_add (summary : Summary) {m n : Nat} (fits : summary.visited.val + m + n ≤ U64.max) :
    visit (visit summary m) n = visit summary (m + n) := by
  have mFits : summary.visited.val + m ≤ U64.max := by omega
  simp [visit, clockWord_exact mFits, Nat.add_assoc]

private theorem scanPrefix_settled (now delay : U64) (s : PacketSpace) (streams : Streams)
    (summary : Summary) (count pos : Nat)
    (settled : ∀ n, n < count → s.sent_outstanding.val.getD (physicalSlot s (pos + n)) false = false)
    (visits : summary.visited.val + count ≤ U64.max) :
    scanPrefix now delay count pos (s, streams, summary) = (s, streams, visit summary count) := by
  induction count generalizing pos summary with
  | zero =>
    simp [scanPrefix, visit, clockWord_val]
  | succ n ih =>
    have first := settled 0 (by omega)
    simp only [Nat.add_zero] at first
    have rest (i : Nat) (inside : i < n) :
        s.sent_outstanding.val.getD (physicalSlot s (pos + 1 + i)) false = false := by
      rw [show pos + 1 + i = pos + (i + 1) by omega]
      exact settled (i + 1) (by omega)
    have checked : (visit summary 1).visited.val = summary.visited.val + 1 := clockWord_exact (by omega)
    have budget : (visit summary 1).visited.val + n ≤ U64.max := by omega
    simp only [scanPrefix, scanOne, slotAt_value, first, Bool.false_eq_true, ite_false,
      ih _ _ rest budget, visit_add summary (m := 1) (n := n) (by omega), Nat.add_comm n 1]

private theorem scanPrefix_split (now delay : U64) (first second pos : Nat)
    (state : PacketSpace × Streams × Summary) :
    scanPrefix now delay (first + second) pos state =
      scanPrefix now delay second (pos + first) (scanPrefix now delay first pos state) := by
  induction first generalizing pos state with
  | zero => simp [scanPrefix]
  | succ k ih =>
    rcases state with ⟨s, streams, summary⟩
    simp only [Nat.succ_add, scanPrefix, ih, show pos + 1 + k = pos + (k + 1) by omega]

private def pack (state : PacketSpace × Streams × Summary) :=
  let (s, streams, summary) := state
  (s.next, s.largest_acked, s.acked_any, s.base, s.head, s.len, s.sent_time, s.sent_bytes,
    s.sent_outstanding, s.sent_eliciting, s.sent_stream, s.sent_offset, s.sent_stream_bytes,
    s.in_flight, s.largest_received, s.received_any, s.receive_floor, s.range_low, s.range_high,
    s.ranges, s.ack_owed, s.largest_eliciting, s.sent_fin, s.sent_acknowledged, s.fin_packets,
    s.loss_time_ms, streams, summary)

private theorem detect_lost_loop_spec (s : PacketSpace) (streams : Streams) (now delay : U64)
    (summary : Summary) (pos : Usize) (ring : Ring s)
    (visits : summary.visited.val + (scanEnd s - pos.val) ≤ U64.max)
    (losses : summary.lost.val + (scanEnd s - pos.val) ≤ U64.max) :
    s.detect_lost_loop streams now delay summary pos =
      ok (pack (scanPrefix now delay (scanEnd s - pos.val) pos.val (s, streams, summary))) := by
  generalize fuelEq : scanEnd s - pos.val = fuel at visits losses ⊢
  induction fuel using Nat.strong_induction_on generalizing s streams summary pos with
  | _ fuel ih =>
    rw [PacketSpace.detect_lost_loop.eq_1]
    have ⟨length, head, base, ceiling⟩ := ring
    by_cases present : pos.val < s.len.val
    · have presentWord : pos < s.len := by scalar_tac
      rw [ite_eq_left presentWord]
      have cast := QuicStreamSend.usize_u64 pos
      have numberFits : s.base.val + (UScalar.cast .U64 pos).val ≤ U64.max := by
        rw [cast]
        scalar_tac
      obtain ⟨number, numberRun, numberEq⟩ := ok_of_spec (U64.add_spec numberFits)
      rw [cast] at numberEq
      simp only [lift, bind_ok, numberRun]
      by_cases below : number.val < s.largest_acked.val
      · have earlier : ¬ s.largest_acked ≤ number := by scalar_tac
        rw [ite_eq_right earlier]
        have inPrefix : pos.val < scanEnd s := (scanEnd_before s _).mpr ⟨present, by omega⟩
        have positive : 0 < fuel := by omega
        have sumFits : s.head.val + pos.val ≤ Usize.max := by scalar_tac
        obtain ⟨index, indexRun, indexEq⟩ := ok_of_spec (Usize.add_spec sumFits)
        have divisor : (128#usize : Usize).val ≠ 0 := by decide
        obtain ⟨row, rowRun, rowEq⟩ := ok_of_spec (Usize.rem_spec (x := index) (y := 128#usize) divisor)
        have atRow : row.val = physicalSlot s pos.val := by
          simpa only [physicalSlot, indexEq, show (128#usize : Usize).val = 128 from rfl] using rowEq
        have within : row.val < 128 := by rw [atRow]; exact Nat.mod_lt _ (by decide)
        have modelRow : slotAt s pos.val = row :=
          UScalar.eq_of_val_eq ((slotAt_value s pos.val).trans atRow.symm)
        simp only [indexRun, SENT_SLOTS, rowRun, bind_ok]
        have readSpec : s.sent_outstanding.index_usize row ⦃ b =>
            s.sent_outstanding.val.getD row.val false = b ⦄ := by
          step as ⟨bit, read⟩
          exact getD_read _ _ _ _ within read
        obtain ⟨bit, bitRun, bitEq⟩ := ok_of_spec readSpec
        rw [bitRun, bind_ok]
        cases bit
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have groupFits : number.val + 8 ≤ U64.max := by scalar_tac
          obtain ⟨skip, skipRun, whole⟩ := ok_of_spec
            (QuicPacketRetention.settled_loss_group_spec s pos row number groupFits (by omega) bitEq)
          rw [skipRun, bind_ok]
          have advance (n : Usize) (nPos : 0 < n.val) (inScan : n.val ≤ fuel)
              (settled : ∀ i, i < n.val →
                s.sent_outstanding.val.getD (physicalSlot s (pos.val + i)) false = false) :
              (do
                let visited ← summary.visited + (UScalar.cast .U64 n)
                let next ← pos + n
                s.detect_lost_loop streams now delay { summary with visited := visited } next) =
                ok (pack (scanPrefix now delay fuel pos.val (s, streams, summary))) := by
            have countFits : summary.visited.val + n.val ≤ U64.max := by omega
            obtain ⟨visited, addVisits, visitedEq⟩ := ok_of_spec
              (U64.add_spec (x := summary.visited) (y := UScalar.cast .U64 n)
                (by simpa only [QuicStreamSend.usize_u64] using countFits))
            rw [QuicStreamSend.usize_u64] at visitedEq
            have visitedWord : visited = clockWord (summary.visited.val + n.val) :=
              UScalar.eq_of_val_eq (visitedEq.trans (clockWord_exact countFits).symm)
            have scanBound : scanEnd s ≤ s.len.val := Nat.min_le_left ..
            obtain ⟨next, addPos, nextEq⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
            have spent : scanEnd s - next.val = fuel - n.val := by omega
            have rest := ih (fuel - n.val) (by omega) s streams (visit summary n.val) next ring spent
              (by change (clockWord (summary.visited.val + n.val)).val + (fuel - n.val) ≤ U64.max
                  rw [clockWord_exact countFits]; omega)
              (by change summary.lost.val + (fuel - n.val) ≤ U64.max; omega)
            have decomposed := scanPrefix_split now delay n.val (fuel - n.val) pos.val (s, streams, summary)
            rw [Nat.add_sub_of_le inScan, scanPrefix_settled now delay s streams summary _ _ settled countFits,
              ← nextEq] at decomposed
            simp only [addVisits, bind_ok, addPos, visitedWord]
            exact decomposed.symm ▸ rest
          cases skip
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have ordinary := advance 1#usize (by decide) (by scalar_tac) (by
              intro i hi
              have zero : i = 0 := by scalar_tac
              simpa only [zero, Nat.add_zero, ← atRow] using bitEq)
            have one : UScalar.cast .U64 (1#usize : Usize) = 1#u64 := by
              apply UScalar.eq_of_val_eq
              rw [QuicStreamSend.usize_u64]
              rfl
            simpa only [one] using ordinary
          · simp only [↓reduceIte, RECOVERY_GROUP]
            obtain ⟨endNumber, endPosition, contiguous, idle⟩ := whole rfl
            have groupInScan : pos.val + 8 ≤ scanEnd s := by unfold scanEnd; omega
            apply advance 8#usize (by decide) (by scalar_tac)
            intro i hi
            have here : physicalSlot s (pos.val + i) = row.val + i := by
              unfold physicalSlot at atRow ⊢
              rw [← Nat.add_assoc, ← Nat.mod_add_mod, ← atRow, Nat.mod_eq_of_lt (by
                change i < 8 at hi
                omega)]
            rw [here]
            exact idle i (by scalar_tac)
        · simp only [↓reduceIte]
          have fits : number.val < 2 ^ 62 := by omega
          obtain ⟨⟨t, ready, stats⟩, stepRun, applied⟩ := ok_of_spec
            (scan_outstanding_spec now delay number row s streams summary within fits (by omega))
          obtain ⟨_, checked, _⟩ := ok_of_spec (QuicAckSyntax.lost_by_spec s row number now delay within fits)
          rw [checked, bind_ok] at stepRun ⊢
          rw [stepRun, bind_ok]
          have addFits : stats.visited.val + 1 ≤ U64.max := by
            have before : stats.visited = summary.visited := by
              have exactVisits := congrArg (fun x : PacketSpace × Streams × Summary => x.2.2.visited) applied
              rw [exactVisits]
              unfold scanOutstanding
              split <;> rfl
            rw [before]
            omega
          obtain ⟨visited, addVisits, visitedEq⟩ := ok_of_spec (U64.add_spec (x := stats.visited) (y := 1#u64) addFits)
          have visitedWord : visited = clockWord (stats.visited.val + 1) :=
            UScalar.eq_of_val_eq (visitedEq.trans (clockWord_exact addFits).symm)
          obtain ⟨next, addPos, nextEq⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
          change next.val = pos.val + 1 at nextEq
          have model : scanOne now delay pos.val s streams summary = (t, ready, visit stats 1) := by
            simp only [scanOne, modelRow, bitEq, ↓reduceIte, ← numberEq, ← applied]
          obtain ⟨shape, largest⟩ := scanOne_cursor now delay pos.val s streams summary
          obtain ⟨counted, lostCount⟩ := scanOne_counters now delay pos.val s streams summary (by omega)
          rw [model] at shape largest counted lostCount
          have sameEnd : scanEnd t = scanEnd s := by
            unfold scanEnd
            rw [shape.1, shape.2.2.1, largest]
          have rest := ih (fuel - 1) (by omega) t ready (visit stats 1) next (shape.ring ring)
            (by omega) (by dsimp at counted; omega) (by dsimp at lostCount; omega)
          have expanded : scanPrefix now delay fuel pos.val (s, streams, summary) =
              scanPrefix now delay (fuel - 1) next.val (t, ready, visit stats 1) := by
            conv => lhs; rw [show fuel = (fuel - 1) + 1 by omega]
            simp only [scanPrefix, model, nextEq]
          change (do
            let visited ← stats.visited + 1#u64
            let next ← pos + 1#usize
            t.detect_lost_loop ready now delay { stats with visited } next) = _
          simp only [addVisits, bind_tc_ok, addPos, visitedWord, expanded]
          exact rest
      · have stop : s.largest_acked ≤ number := by scalar_tac
        have done : fuel = 0 := by
          have noEarlier : ¬ pos.val < scanEnd s := by rw [scanEnd_before]; omega
          omega
        simp only [ite_eq_left stop, done, scanPrefix, pack]
    · have absent : ¬ pos < s.len := by scalar_tac
      have done : fuel = 0 := by
        have noEarlier : ¬ pos.val < scanEnd s := by rw [scanEnd_before]; omega
        omega
      simp only [ite_eq_right absent, done, scanPrefix, pack]

/-- The batched translated scan and the scalar reference agree on every output field. -/
theorem detect_lost_spec (s : PacketSpace) (streams : Streams) (now delay : U64)
    (summary : Summary) (ring : Ring s) (visits : summary.visited.val + scanEnd s ≤ U64.max)
    (losses : summary.lost.val + scanEnd s ≤ U64.max) :
    s.detect_lost streams now delay summary = ok (reference s streams now delay summary) := by
  unfold PacketSpace.detect_lost reference
  by_cases noted : s.acked_any = true
  · rw [ite_eq_left noted, ite_eq_left noted]
    have loop := detect_lost_loop_spec { s with loss_time_ms := none } streams now delay summary
      0#usize ring visits losses
    change _ = ok (pack (scanPrefix now delay (scanEnd s) 0
      ({ s with loss_time_ms := none }, streams, summary))) at loop
    rw [loop]
    simp only [bind_ok, pack]
    generalize scanPrefix now delay (scanEnd s) 0 ({ s with loss_time_ms := none }, streams, summary) = out
    obtain ⟨after, ready, stats⟩ := out
    cases after
    rfl
  · simp [noted]

#print axioms lose_spec
#print axioms detect_lost_spec

open QuicAckSyntax QuicShapeProofs

/-- A valid ACK returns the exact cursor, ACK marks, FIN settlements and
threshold recovery state, including the cached deadline and all counters. -/
theorem read_ack_frame_spec (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (ecn : Bool) (now delay : U64) (summary : Summary)
    (fields : Prefix payload start) (rangeEnd frameEnd : Usize)
    (firstFits : fields.first ≤ fields.largest) (sent : fields.largest < space.next)
    (ranges : Ranges payload fields.afterFirst
      (fields.largest.val - fields.first.val) fields.count.val rangeEnd)
    (ecnTail : EcnTail payload rangeEnd ecn frameEnd) (ring : Ring space)
    (consistent : AckConsistent space) (rows : FinRowsFit space)
    (emptyFin : space.fin_packets = 0#usize → ∀ i, i < space.len.val →
      space.sent_fin.val.getD ((space.head.val + i) % 128) false = false)
    (visitedFits : summary.visited.val + 384 ≤ U64.max)
    (ackedFits : summary.acked.val + 256 ≤ U64.max)
    (lostFits : summary.lost.val + 128 ≤ U64.max)
    (rangesFit : summary.ranges.val + 1 + (payload.length - fields.afterFirst.val) ≤ U64.max) :
    ∃ marked noted finStreams finSummary,
      Marks marked space (fun n =>
        (fields.largest.val - fields.first.val ≤ n ∧ n ≤ fields.largest.val) ∨
          RangesCover payload fields.afterFirst (fields.largest.val - fields.first.val) n
            fields.count.val) ∧
      noted = { marked with
        acked_any := true
        largest_acked := if space.acked_any && (decide (fields.largest ≤ space.largest_acked)) then
          space.largest_acked else fields.largest } ∧
      FinsSettled finStreams streams (fun stream => ∃ i, i < noted.len.val ∧ FinAt noted i stream) ∧
      finSummary.ranges.val = summary.ranges.val + 1 + fields.count.val ∧
      let (after, ready, observed) := reference noted finStreams now delay finSummary
      (do
        let (out, marked, ready, stats) ← space.read_ack_frame streams payload start ecn summary
        match out with
        | .Err error => ok (core.result.Result.Err error, marked, ready, stats)
        | .Ok read =>
          let (after, ready, stats) ← marked.detect_lost ready now delay stats
          ok (core.result.Result.Ok read.end, after, ready, stats)) =
            ok (core.result.Result.Ok frameEnd, after, ready, observed) := by
  obtain ⟨marked, noted, fins, counters, marks, notedExact, settled, rangeCount, visits, losses, decoded⟩ :=
    read_ack_frame_to_loss space streams payload start ecn now delay summary fields rangeEnd frameEnd
      firstFits sent ranges ecnTail ring consistent rows emptyFin (by omega) ackedFits rangesFit
  refine ⟨marked, noted, fins, counters, marks, notedExact, settled, rangeCount, ?_⟩
  have notedRing : Ring noted := by rw [notedExact]; exact marks.shape.ring ring
  have occupancy := ring.1
  have sameLen : noted.len = space.len := by rw [notedExact]; exact marks.shape.1
  have scanBound : scanEnd noted ≤ space.len.val := by rw [← sameLen]; exact Nat.min_le_left ..
  rw [detect_lost_spec noted fins now delay counters notedRing
    (by omega) (by rw [losses]; omega), bind_ok] at decoded
  generalize reference noted fins now delay counters = output at decoded ⊢
  rcases output with ⟨after, ready, observed⟩
  convert decoded using 1 <;> congr 1

#print axioms read_ack_frame_spec

/-- The public ACK reader detects losses and retires the same exact draft. -/
theorem read_ack_spec (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (ecn : Bool) (now delay : U64) (summary : Summary)
    (read : AckRead) (marked after : PacketSpace) (ackStreams ready : Streams)
    (ackSummary stats : Summary)
    (decoded : space.read_ack_frame streams payload start ecn summary =
      ok (.Ok read, marked, ackStreams, ackSummary))
    (lossRead : marked.detect_lost ackStreams now delay ackSummary = ok (after, ready, stats))
    (ring : Ring after) (fins : QuicPacketRetention.FinCount after) :
    ∃ retained, space.read_ack streams payload start ecn now delay summary =
      ok (.Ok read.end, retained, ready, stats) ∧ QuicPacketRetention.Pruned after retained := by
  obtain ⟨retained, retired, pruned⟩ := ok_of_spec (QuicPacketRetention.retire_spec after ring fins)
  exact ⟨retained, by simp [PacketSpace.read_ack, decoded, lossRead, retired], pruned⟩

#print axioms read_ack_spec

/-- A payload containing just one successful ACK commits the resulting
draft, retires acknowledged prefix rows, and carries the peer CID table,
the connection-level state and the CRYPTO bytes through. `walk` is the
walk after the ACK frame, which owes no PATH_RESPONSE. -/
theorem read_frames_ack_only (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize)
    (recovery : Recovery) (payload : Slice U8) (ecn : Bool) (context : AckContext)
    (marked : PacketSpace) (ackStreams : Streams) (walk : Walk) (read : AckRead) (delay : U64)
    (after : PacketSpace) (ready : Streams) (stats : Summary)
    (fit : walk.responses = Responses.Fit)
    (inside : 0 < payload.length)
    (tag : payload.index_usize 0#usize = ok (if ecn then 3#u8 else 2#u8))
    (decoded : space.read_ack_frame streams payload 1#usize ecn
      ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩ =
        ok (.Ok { read with «end» := Slice.len payload }, marked, ackStreams, walk.summary))
    (recovered : ack_recovery recovery marked { read with «end» := Slice.len payload }
      ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩ walk.summary context = ok walk.recovery)
    (delayRead : rtt_loss_delay walk.recovery.rtt = ok delay)
    (lossRead : marked.detect_lost ackStreams context.now_ms delay walk.summary = ok (after, ready, stats))
    (rangeCount : walk.summary.ranges ≠ 0#u64) (ring : Ring after)
    (fins : QuicPacketRetention.FinCount after) :
    ∃ retained, read_frames space streams peer link crypto recovery payload context =
      ok (.Ok stats, retained, ready, peer, link, crypto,
        { walk.recovery with timer_set := if stats.lost != walk.summary.lost then context.now_ms else walk.recovery.timer_set }) ∧
      QuicPacketRetention.Pruned after retained := by
  obtain ⟨walkRecovery, walkSummary, walkResponses⟩ := walk
  subst fit
  dsimp only at *
  have entered : (0#usize : Usize) < Slice.len payload := by
    rw [UScalar.lt_equiv, Slice.len_val]
    exact inside
  obtain ⟨next, added, advanced⟩ := ok_of_spec
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have nextExact : (0#usize : Usize) + 1#usize = ok 1#usize :=
    (UScalar.eq_of_val_eq advanced : next = 1#usize) ▸ added
  let initialWalk : Walk :=
    ⟨recovery, ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩, Responses.Fit⟩
  let walk : Walk := ⟨walkRecovery, walkSummary, Responses.Fit⟩
  let finished : Walk := ⟨{ walkRecovery with
    timer_set := if stats.lost != walkSummary.lost then context.now_ms else walkRecovery.timer_set },
    stats, Responses.Fit⟩
  have frame := read_frame_ack space streams peer link crypto initialWalk payload 0#usize 1#usize ecn
    context tag nextExact
  simp (config := { autoUnfold := true }) only [read_ack_step, initialWalk, decoded, bind_ok, recovered] at frame
  change read_frame space streams peer link crypto initialWalk payload 0#usize context =
    ok (core.result.Result.Ok (Slice.len payload), marked, ackStreams, peer, link, crypto, walk) at frame
  obtain ⟨retained, retired, pruned⟩ := ok_of_spec (QuicPacketRetention.retire_spec after ring fins)
  have last : read_frames_in_order_loop marked ackStreams peer link crypto walk payload context
      (Slice.len payload) = ok (.Ok (), retained, ready, peer, link, crypto, finished) := by
    rw [read_frames_in_order_loop.eq_1, ite_eq_right (lt_irrefl _)]
    simp [walk, rangeCount, delayRead, lossRead, retired, finished]
    split <;> simp_all
  have ordered : read_frames_in_order space streams peer link crypto initialWalk payload context =
      ok (.Ok (), retained, ready, peer, link, crypto, finished) := by
    unfold read_frames_in_order
    rw [read_frames_in_order_loop.eq_1, ite_eq_left entered, frame, bind_ok]
    exact last
  have nonempty : core.slice.Slice.is_empty payload = ok false := by
    simp [core.slice.Slice.is_empty, Nat.ne_of_gt inside]
  refine ⟨retained, ?_, pruned⟩
  unfold read_frames
  rw [nonempty, bind_ok]
  dsimp only [initialWalk] at ordered
  cases ecn <;> simp (config := { autoUnfold := true, decide := true }) only [tag, bind_ok, Summary.new, ↓reduceIte] <;>
    rw [ordered, bind_ok] <;> rfl

#print axioms read_frames_ack_only

end QuicPacketLoss
