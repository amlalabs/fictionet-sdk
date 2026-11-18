module

public import QuicShapeProofs
import Table

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape

namespace QuicAckSyntax

/-- RFC 9000 section 19.3.1. Each additional ACK range supplies a gap
and length. Both offsets are measured down from the preceding range.
Zero additional ranges consume no bytes. -/
def Ranges (payload : Slice U8) (start : Usize) (low : Nat) :
    Nat → Usize → Prop
  | 0, stop => stop = start
  | count + 1, stop =>
    ∃ (gap length : U64) (afterGap afterLength : Usize),
      read_varint payload start = ok (some (gap, afterGap)) ∧
      read_varint payload afterGap = ok (some (length, afterLength)) ∧
      gap.val + 2 ≤ low ∧ length.val ≤ low - gap.val - 2 ∧
      Ranges payload afterLength (low - gap.val - 2 - length.val) count stop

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

/-- If a decoded prefix names a sent packet and a fitting first range but
the rest of the range sequence is malformed, the translated ACK entry
point rejects before affecting flight, stream FINs, or any summary field. -/
theorem read_ack_rejects_bad_ranges (space : PacketSpace) (streams : Streams)
    (payload : Slice U8) (start : Usize) (ecn : Bool) (timing : AckTiming) (summary : Summary)
    (fields : Prefix payload start)
    (firstFits : fields.first ≤ fields.largest) (sent : fields.largest < space.next)
    (invalid : ∀ stop, ¬ Ranges payload fields.afterFirst
      (fields.largest.val - fields.first.val) fields.count.val stop) :
    space.read_ack_frame streams payload start ecn timing summary =
      ok (.Err .FrameEncoding, space, streams, summary) := by
  obtain ⟨firstResult, readFirst, firstSpec⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.read_varint_spec payload fields.afterCount)
  have firstRead : firstResult = some (fields.first, fields.afterFirst) := by
    simpa only [Result.ok.injEq] using readFirst.symm.trans fields.firstRead
  obtain ⟨_, inside, _, _⟩ := firstSpec _ _ firstRead
  obtain ⟨low, sub, value, _⟩ := TableProofs.ok_of_spec (U64.sub_spec firstFits)
  obtain ⟨result, ran, exactResult, _⟩ := TableProofs.ok_of_spec
    (validate_ack_ranges_spec payload fields.afterFirst low fields.count inside)
  have noneResult : result = none := by
    cases result with
    | none => rfl
    | some stop =>
      exact False.elim (invalid stop (by simpa only [value] using (exactResult stop).mp rfl))
  suffices executed : space.read_ack_frame streams payload start ecn timing summary ⦃ out =>
      out = (.Err .FrameEncoding, space, streams, summary) ⦄ by
    obtain ⟨out, executed, rfl⟩ := TableProofs.ok_of_spec executed
    exact executed
  unfold PacketSpace.read_ack_frame
  have exactRead {α : Type} {call : Result α} {expected : α} (h : call = ok expected) :
      call ⦃ out => out = expected ⦄ := by
    simp [h]
  step with exactRead fields.largestRead as ⟨largest, equal⟩
  subst largest
  step with exactRead fields.delayRead as ⟨delay, equal⟩
  subst delay
  step with exactRead fields.countRead as ⟨count, equal⟩
  subst count
  step with exactRead fields.firstRead as ⟨first, equal⟩
  subst first
  change (if fields.first > fields.largest then _ else _) ⦃ _ ⦄
  simp only [show ¬ fields.largest < fields.first by scalar_tac,
    show ¬ space.next ≤ fields.largest by scalar_tac, ↓reduceIte, sub, bind_ok,
    ran, noneResult, WP.spec_ok]

#print axioms validate_ack_ranges_spec
#print axioms read_ack_rejects_bad_ranges

end QuicAckSyntax
