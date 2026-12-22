import TcpLayer.Effect.Arrive.TakeText
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.Early
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Join
import TcpLayer.Lemmas.Close.Arrive.TextSpec.RingWrite
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveNoteUrgentExactSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Runs.Mem.RunsAddAtMemSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64

/-! # TcpLayerTopCloseArriveTextSpec: an in-order take_text with a kept FIN in an open frame -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem keptFin_no_text_at_join {start joined position text edge room finish : Nat}
    (inOrder : position ≤ start) (progress : start ≤ joined) (beforeFin : joined < finish)
    (windowFits : edge - start ≤ room)
    (pastCopy : start + min (min (min (text - (start - position)) (edge - start)) room)
      (finish - start) ≤ joined) :
    ¬ (max position start ≤ joined ∧ joined < min (position + text) edge) := by
  intro incoming
  obtain ⟨throughText, inWindow⟩ := Nat.lt_min.mp incoming.2
  have suffix : joined - start < text - (start - position) := by omega
  have span : joined - start < edge - start := by omega
  have marker : joined - start < finish - start := by omega
  have beforeCopy := Nat.lt_min.mpr
    ⟨Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨suffix, span⟩, span.trans_le windowFits⟩, marker⟩
  omega

/-- **In-order text on a row holding the peer's FIN beyond RCV.NXT**
(`KeptFin`), from ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2: an `OpenTextStep`
(the text taken up to the kept FIN, which `arrive_fin` takes when the text
or the held runs reach it), the receive edge kept; with the state kept, the
FIN stays pending with its backing run and the ring's bytes read back. -/
theorem take_text_inorder_kept_open_frame (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (sound : ColdMaskSound c)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (inOrder : position.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - position.val < seg.text.val)
    (fit : seg.at.val + seg.text.val ≤ bytes.length) :
    ∃ whole final, arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, final) ∧
      OpenTextStep c final ∧ final.recv.edge = c.recv.edge ∧
      (c.recv.fin = false → final.state = c.state →
        final.recv.fin = false ∧ final.recv_cold = c.recv_cold ∧
        final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧
        TextHostFrame c final ∧ TextTimerFrame c final ∧
        ((seg.flags &&& arrive.FIN) = 0#u8 →
          (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
            held.2 = c.recv_cold.early_fin.val) →
          final.recv.next.val < c.recv_cold.early_fin.val ∧
          (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view final.early.rows) final.early.len,
            held.2 = c.recv_cold.early_fin.val) ∧
          PendingFinReceiveBytes iR iM eR eM lwB lwE c final seg bytes position ∧ final.ack_owed = true ∧
          final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8)) ∧
      (CappedTextBeforeFinRun iR iM eR eM lwB lwE c seg position → final.state = c.state) := by
  have finAhead : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
  have finInside : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
  obtain ⟨diff, difference, differenceVal⟩ := sub_ok c.recv.next position inOrder
  let skipped := UScalar.cast .Usize diff
  have skippedValue : skipped.val = c.recv.next.val - position.val := by
    dsimp only [skipped]
    rw [UScalar.cast_val_eq, differenceVal]
    apply Nat.mod_eq_of_lt
    exact Nat.lt_trans newText (by simpa using seg.text.hBounds)
  obtain ⟨offered, offerRun, offerValue⟩ := sub_ok seg.text skipped (by omega)
  have offeredLen : offered.val = seg.text.val - (c.recv.next.val - position.val) := by
    rw [offerValue, skippedValue]
  obtain ⟨window, windowRun, windowValue⟩ := receive_window_total iR iM eR eM c
  change window.val = c.recv.edge.val - c.recv.next.val at windowValue
  obtain ⟨limited, limitRun, limitValue⟩ := TcpEffect.min64_exists (UScalar.cast .U64 offered) window
  obtain ⟨space, spaceRun, spaceValue⟩ := conn_room_total iR iM eR eM lwB c ringWf
  obtain ⟨roomLimited, roomRun, roomValue⟩ := TcpEffect.min64_exists limited space
  rw [cast_u64_usize, offeredLen, windowValue] at limitValue
  rw [limitValue, spaceValue] at roomValue
  let count := UScalar.cast .Usize roomLimited
  have countValue : count.val = roomLimited.val := by
    dsimp only [count]
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have capacity := slice_len_lt_usize_bits (lwB.view c.recv_buffer.storage)
    omega
  have notAhead : ¬ position > c.recv.next := by change ¬ c.recv.next.val < position.val; omega
  have notSkipped : ¬ skipped ≥ seg.text := by change ¬ seg.text.val ≤ skipped.val; omega
  have maxBytes := usize_max_ge_slice_len bytes
  obtain ⟨from_, fromRun, fromValue⟩ := add_ok seg.at skipped (by omega)
  have fits : TcpEffect.TakeTextFit iR iM eR eM c seg position skipped offered count from_ :=
    { notPast := notAhead
      skipped := ⟨diff, differenceVal, rfl⟩
      someNew := notSkipped
      offered_val := offerValue
      count_val := ⟨window, space, windowRun, spaceRun, by omega⟩
      start_val := fromValue }
  by_cases earlyEmpty : c.early.len = 0#usize
  · obtain ⟨to_, toRun, toValue⟩ := add_ok from_ count (by omega)
    obtain ⟨text, sliceRun, _, sliceLen⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := from_, «end» := to_ } bytes
        (by change from_.val ≤ to_.val; omega)
        (by change to_.val ≤ bytes.length; omega))
    have len : text.len = count := UScalar.eq_of_val_eq (by rw [Slice.len_val]; dsimp only at sliceLen; omega)
    obtain ⟨buffer, writeRun, _⟩ :=
      ring_write_total_spec iR iM lwB c.recv_buffer text ringWf (by dsimp only at sliceLen; omega)
    rw [len] at writeRun
    have wide : (UScalar.cast .U64 count).val = count.val := cast_u64_usize count
    obtain ⟨next, nextRun, nextVal⟩ := add_ok c.recv.next (UScalar.cast .U64 count) (by
      have limit : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      rw [u64_max_eq, wide]
      omega)
    let changed : conn.Conn B E := { c with
      incarnation.recv.next := next, recv_buffer := buffer, changed := true }
    obtain ⟨owed, timers, textRun, timer, timeWait, persist, idle, wake, keepAck⟩ :=
      text_taken_total_spec iR iM eR eM changed
    let final : conn.Conn B E := { changed with
      incarnation.ack_owed := owed, incarnation.timers := timers,
      incarnation.recv.unacknowledged := core.num.U8.saturating_add changed.recv.unacknowledged 1#u8 }
    refine ⟨decide (count = offered), final, ?_,
      openTextStep_of_keep ⟨rfl, rfl, rfl, timer, keepAck, sound, ?_, Or.inl state, fun _ => ⟨timeWait, rfl⟩⟩, rfl,
      fun fresh _ => ⟨fresh, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ⟨rfl, timer, persist, timeWait, idle, wake⟩, fun _ backing => by
        obtain ⟨held, member, _⟩ := backing
        simp [TcpLayerSackInv.boardOf, earlyEmpty] at member⟩, fun _ => rfl⟩
    swap
    · change next.val ≤ c.recv.edge.val
      omega
    exact (TcpEffect.take_text_effect iR iM eR eM c seg bytes position _ _).mpr (.new fits
      (.plain earlyEmpty (by rw [TcpEffect.textFrom, toRun, bind_ok]; exact sliceRun) writeRun
        (nextVal.trans (congrArg (_ + ·) wide))) textRun)
  · obtain ⟨finRoom, finRoomRun, finRoomValue⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM c
    change finRoom.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
      c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at finRoomValue
    rw [ite_eq_left_of_eq_true _ _ (eq_true finAhead)] at finRoomValue
    obtain ⟨cappedWide, capRun, capValue⟩ := TcpEffect.min64_exists (UScalar.cast .U64 count) finRoom
    rw [cast_u64_usize, countValue, roomValue, finRoomValue] at capValue
    let capped := UScalar.cast .Usize cappedWide
    have cappedValue : capped.val = cappedWide.val := by
      dsimp only [capped]
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have capacity := slice_len_lt_usize_bits (lwB.view c.recv_buffer.storage)
      omega
    obtain ⟨to_, toRun, toValue⟩ := add_ok from_ capped (by omega)
    obtain ⟨text, sliceRun, sliceContents, sliceLen⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := from_, «end» := to_ } bytes
        (by change from_.val ≤ to_.val; omega)
        (by change to_.val ≤ bytes.length; omega))
    dsimp only at sliceLen sliceContents
    let high := min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
    obtain ⟨writtenRow0, writeRun0, writtenEq, writtenWf, writtenCapacity, writtenStart,
      writtenLen, _, oldBytes, uncoveredBytes⟩ :=
      TcpLayerTopDataRunsMem.arrive_write_uncovered_bytes_spec lwB lwE c c.recv.next text
        c.recv.next.val high ringWf runs (Nat.le_refl _) (by omega) (by
          have limitVal : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
          have maxValue : U64.max = 2 ^ 64 - 1 := by
            rw [U64.max_def]
            simp only [U64.numBits, UScalarTy.numBits]
          rw [maxValue]
          omega)
    let written := writtenRow0.recv_buffer
    have writeRun : arrive.Conn.write_uncovered iR iM eR eM c c.recv.next text =
        ok { c with recv_buffer := written } := writeRun0.trans (congrArg ok writtenEq)
    obtain ⟨extended, extendRun, extendStorage, extendStart, extendLen, extendWf⟩ :=
      ring_extend_total_spec iR iM lwB written capped writtenWf (by rw [writtenCapacity, writtenLen]; omega)
    have wide : (UScalar.cast .U64 capped).val = capped.val := cast_u64_usize capped
    obtain ⟨newNext, newNextRun, newNextValue⟩ := add_ok c.recv.next (UScalar.cast .U64 capped) (by
      have limitVal : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      rw [u64_max_eq, wide]
      omega)
    let writtenRow : conn.Conn B E := { c with incarnation.recv.next := newNext, recv_buffer := extended }
    have highEq : min writtenRow.recv.edge.val (writtenRow.recv.next.val +
          ((lwB.view writtenRow.recv_buffer.storage).length - writtenRow.recv_buffer.len.val)) = high := by
      change min c.recv.edge.val (newNext.val + ((lwB.view extended.storage).length - extended.len.val)) = high
      dsimp only [high]
      congr 1
      rw [extendStorage, writtenCapacity, extendLen, writtenLen, newNextValue, wide]
      omega
    have newRuns : TcpLayerSackInv.RunsInv lwE writtenRow.early c.recv.next.val
        (min writtenRow.recv.edge.val
          (writtenRow.recv.next.val +
            ((lwB.view writtenRow.recv_buffer.storage).length - writtenRow.recv_buffer.len.val))) := by
      rw [highEq]
      exact runs
    have lo : c.recv.next.val ≤ writtenRow.recv.next.val := by
      change c.recv.next.val ≤ newNext.val
      omega
    have wnd : writtenRow.recv.next.val ≤ writtenRow.recv.edge.val := by
      change newNext.val ≤ c.recv.edge.val
      omega
    obtain ⟨finFlag, hadFin, _⟩ :=
      TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.has_spec seg.flags arrive.FIN)
    let finHere : Bool := (finFlag && capped = offered) && newNext < c.recv.edge
    have selected : ∃ row,
        (if finHere then ok writtenRow else arrive.Conn.join_early_held iR iM eR eM writtenRow) = ok row ∧
          OpenTextStep c row ∧ row.recv.edge = c.recv.edge ∧
          (c.recv.fin = false → row.state = c.state →
            row.recv.fin = false ∧ row.recv_cold = c.recv_cold ∧
            row.recv.urgent = c.recv.urgent ∧ row.reports = c.reports ∧
            TextHostFrame c row ∧ TextTimerFrame c row ∧
            ((seg.flags &&& arrive.FIN) = 0#u8 →
              (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
                held.2 = c.recv_cold.early_fin.val) →
              row.recv.next.val < c.recv_cold.early_fin.val ∧
              (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
                held.2 = c.recv_cold.early_fin.val) ∧
              PendingFinReceiveBytes iR iM eR eM lwB lwE c row seg bytes position ∧ row.ack_owed = true ∧
              row.recv.unacknowledged = c.recv.unacknowledged)) ∧
          (CappedTextBeforeFinRun iR iM eR eM lwB lwE c seg position → row.state = c.state) := by
      by_cases here : finHere = true
      · refine ⟨writtenRow, ite_eq_left here,
          openTextStep_of_keep ⟨rfl, rfl, rfl, rfl, fun h => h, sound, wnd, Or.inl state, fun _ => ⟨rfl, rfl⟩⟩, rfl,
          (fun fresh _ => ⟨fresh, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩,
            ⟨rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩, ?_⟩), fun _ => rfl⟩
        intro noFin _
        have noFlag : finFlag = false := by
          have decoded := TcpLayerHas.has_eq seg.flags arrive.FIN
          have zero : ((0#u8) != 0#u8) = false := by decide
          rw [hadFin, noFin, zero] at decoded
          exact TcpLayerArrive.ok_inj decoded
        simp [finHere, noFlag] at here
      · obtain ⟨beforeFin, joined, jun, savedEdge, finBefore, savedIrs, urgentBefore, coldBefore, stateBefore, _, _,
          reportsBefore, owedBefore, unackBefore, hostBefore, timersBefore, joinedGe, upper, joinedLen,
          joinedStorage, joinedStart, joinedWf, scanned, branch⟩ :=
          join_early_held_readback iR iM eR eM lwB lwE writtenRow c.recv.next.val
            sound extendWf newRuns lo wnd edge
        have writtenKeep : KeepTextStep c writtenRow :=
          ⟨rfl, rfl, rfl, rfl, fun h => h, sound, wnd, Or.inl state, fun _ => ⟨rfl, rfl⟩⟩
        have joinedStep := join_early_held_open_frame iR iM eR eM lwB lwE
            (c := writtenRow) c.recv.next.val state sound extendWf newRuns lo wnd edge jun
        refine ⟨joined, (ite_eq_right here).trans jun, writtenKeep.then_open joinedStep, ?_, ?_, ?_⟩
        · rcases branch with ⟨_, finRun, _⟩ | ⟨_, rfl⟩
          · exact (TcpLayerArrive.arrive_fin_fin_edge iR iM eR eM beforeFin joined finRun).2.trans savedEdge
          · exact savedEdge
        · intro fresh remains
          rcases branch with ⟨⟨_, inside⟩, finRun, _⟩ | ⟨notReached, sameJoined⟩
          · have bound : beforeFin.recv.next.val < seq.LIMIT.val :=
              (show beforeFin.recv.next.val < c.recv.edge.val from inside).trans_le edge
            have beforeState : beforeFin.state = .Established ∨ beforeFin.state = .FinWait1 ∨
                beforeFin.state = .FinWait2 := by rw [stateBefore]; exact state
            exact absurd (remains.trans stateBefore.symm)
              (arrive_fin_fresh iR iM eR eM beforeState (finBefore.trans fresh) bound finRun).2.2
          · rw [sameJoined]
            have writtenHost : TextHostFrame c writtenRow := ⟨rfl, rfl, rfl, rfl, rfl⟩
            have writtenTimers : TextTimerFrame c writtenRow := ⟨rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
            refine ⟨finBefore.trans fresh, coldBefore, urgentBefore, reportsBefore, writtenHost.trans hostBefore,
              writtenTimers.trans timersBefore, ?_⟩
            intro _ backing
            have before : newNext.val ≤ c.recv_cold.early_fin.val := by
              rw [newNextValue, wide, cappedValue, capValue]
              exact (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans
                (Nat.add_sub_of_le finAhead).le
            have notFinished : beforeFin.recv.next ≠ c.recv_cold.early_fin := by
              intro finished
              exact notReached ⟨finished, by rw [finished]; exact kept.2⟩
            obtain ⟨below, retains⟩ := TcpLayerTopDataRunsMem.assemble_runs_retains_fin_before_gap lwE
              newRuns backing before notFinished scanned
            refine ⟨below, retains, ?_, owedBefore, unackBefore⟩
            as_aux_lemma =>
              have nextValue : newNext.val = c.recv.next.val + capped.val :=
                newNextValue.trans (congrArg (c.recv.next.val + ·) wide)
              have scanHigh : newNext.val ≤ high := by dsimp only [high]; omega
              obtain ⟨actual, rest, reads, earlyCapacity, _, upper', remainingRuns, coversRun, gap, maps⟩ :=
                TcpLayerTopDataRunsMem.assemble_runs_reached_mem_spec lwE c.early newNext
                  c.recv.next.val high runs scanHigh
              rw [scanned] at reads
              obtain ⟨readNext, readRuns⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj reads)
              rw [← readNext] at upper' coversRun gap maps
              rw [← readRuns] at maps earlyCapacity
              rw [← readNext, ← readRuns] at remainingRuns
              have remaining : TcpLayerSackInv.RunsInv lwE beforeFin.early beforeFin.recv.next.val c.recv.edge.val :=
                ⟨remainingRuns.len_le, remainingRuns.apart, fun r member =>
                  ⟨(remainingRuns.within r member).1,
                    (remainingRuns.within r member).2.trans (Nat.min_le_left _ _)⟩⟩
              have le : c.recv.next.val ≤ beforeFin.recv.next.val := lo.trans joinedGe
              have len : beforeFin.recv_buffer.len.val =
                  c.recv_buffer.len.val + (beforeFin.recv.next.val - c.recv.next.val) := by
                change beforeFin.recv_buffer.len.val =
                  extended.len.val + (beforeFin.recv.next.val - newNext.val) at joinedLen
                rw [joinedLen, extendLen, writtenLen, nextValue]
                change newNext.val ≤ beforeFin.recv.next.val at joinedGe
                rw [nextValue] at joinedGe
                omega
              have seen (k : Nat) : ringByteAt lwB beforeFin.recv_buffer k =
                  ringByteAt lwB writtenRow0.recv_buffer k := by
                change beforeFin.recv_buffer.storage = extended.storage at joinedStorage
                change beforeFin.recv_buffer.start = extended.start at joinedStart
                exact TcpLayerTopDataRunsMem.ringByteAt_of_storage_eq lwB _ _ k
                  (joinedStorage.trans extendStorage) (joinedStart.trans extendStart)
              have capText : capped.val ≤ seg.text.val - (c.recv.next.val - position.val) := by
                rw [cappedValue, capValue]
                exact (Nat.min_le_left _ _).trans ((Nat.min_le_left _ _).trans (Nat.min_le_left _ _))
              have capWindow : capped.val ≤ c.recv.edge.val - c.recv.next.val := by
                rw [cappedValue, capValue]
                exact (Nat.min_le_left _ _).trans ((Nat.min_le_left _ _).trans (Nat.min_le_right _ _))
              have textSize : text.length = capped.val := by
                rw [sliceLen, toValue, Nat.add_sub_cancel_left]
              have capacity : (lwB.view beforeFin.recv_buffer.storage).length =
                  (lwB.view c.recv_buffer.storage).length := by
                change beforeFin.recv_buffer.storage = extended.storage at joinedStorage
                rw [joinedStorage, extendStorage]
                exact writtenCapacity
              refine ⟨le, savedEdge, savedIrs, len, joinedWf, remaining, ?_, gap, ?_, maps, ?_, ?_, ?_,
                capacity, earlyCapacity⟩
              · intro q lower upper
                by_cases copied : q < newNext.val
                · rw [nextValue] at copied
                  exact Or.inr (keptFin_copy_bounds inOrder lower capText capWindow copied)
                · exact Or.inl (coversRun q (Nat.le_of_not_gt copied) upper)
              · intro room
                change newNext.val ≤ beforeFin.recv.next.val at joinedGe
                rw [nextValue, cappedValue, capValue] at joinedGe
                exact keptFin_no_text_at_join inOrder le below room joinedGe
              · intro k hk
                rw [seen]
                exact oldBytes k hk
              · intro k hk
                dsimp only
                have bound : beforeFin.recv.next.val ≤
                    c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) :=
                  upper'.trans (Nat.min_le_right _ _)
                have available : k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by omega
                rw [seen, uncoveredBytes k available]
                by_cases held : inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
                    (c.recv.next.val + k)
                · have noWrite : ¬ (c.recv.next.val ≤ c.recv.next.val + k ∧
                      c.recv.next.val + k < c.recv.next.val + text.length ∧
                      ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
                        (c.recv.next.val + k)) := fun writes => writes.2.2 held
                  rw [ite_eq_right_of_eq_false _ _ (eq_false noWrite),
                    ite_eq_left_of_eq_true _ _ (eq_true held)]
                · have copied : c.recv.next.val + k < newNext.val := by
                    by_contra later
                    exact held (coversRun _ (by omega) (by omega))
                  have within : k < capped.val := by rw [nextValue] at copied; omega
                  have index : k < text.val.length := by change k < text.length; rwa [textSize]
                  obtain ⟨source, sourceBound⟩ := keptFin_source_index (offset := seg.at.val)
                    inOrder capText within
                  have originalIndex : seg.at.val + (c.recv.next.val + k - position.val) < bytes.val.length :=
                    sourceBound.trans_le fit
                  have sliced : text.val.getD k 0#u8 =
                      bytes.val.getD (seg.at.val + (c.recv.next.val + k - position.val)) 0#u8 := by
                    rw [List.getD_eq_getElem _ _ index, List.getD_eq_getElem _ _ originalIndex]
                    have item : text.val[k]? = bytes.val[seg.at.val + (c.recv.next.val + k - position.val)]? := by
                      rw [sliceContents]
                      have withinSlice : k < to_.val - from_.val := by
                        rw [toValue, Nat.add_sub_cancel_left]
                        exact within
                      simp only [List.slice, List.getElem?_take_of_lt withinSlice, List.getElem?_drop]
                      rw [fromValue, skippedValue, source, Nat.add_assoc]
                    rw [List.getElem?_eq_getElem index, List.getElem?_eq_getElem originalIndex] at item
                    exact Option.some.inj item
                  have writes : c.recv.next.val ≤ c.recv.next.val + k ∧
                      c.recv.next.val + k < c.recv.next.val + text.length ∧
                        ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
                          (c.recv.next.val + k) :=
                    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left index _, held⟩
                  rw [ite_eq_left_of_eq_true _ _ (eq_true writes),
                    ite_eq_right_of_eq_false _ _ (eq_false held), Nat.add_sub_cancel_left, sliced]
              · intro q member
                obtain ⟨old, after⟩ := (maps q).mp member
                obtain ⟨r, oldMember, left, right⟩ := old
                have endBound := (runs.within r oldMember).2.trans (Nat.min_le_right _ _)
                have available : q - c.recv.next.val <
                    (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by omega
                have index : beforeFin.recv_buffer.len.val + (q - beforeFin.recv.next.val) =
                    c.recv_buffer.len.val + (q - c.recv.next.val) := by rw [len]; omega
                have base : c.recv.next.val + (q - c.recv.next.val) = q := by omega
                rw [index, seen, uncoveredBytes _ available, base]
                have noWrite : ¬ (c.recv.next.val ≤ q ∧ q < c.recv.next.val + text.length ∧
                    ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q) :=
                  fun writes => writes.2.2 ⟨r, oldMember, left, right⟩
                exact ite_eq_right_of_eq_false _ _ (eq_false noWrite)
        · rintro ⟨held, member, atMarker, short⟩
          rcases branch with ⟨⟨reached, _⟩, _, _⟩ | ⟨_, sameJoined⟩
          · have before : newNext.val < held.1 := by
              rw [newNextValue, wide, cappedValue, capValue]
              exact short
            have stops := TcpLayerTopDataRunsMem.assemble_runs_stops_before_backed_fin lwE
              newRuns member atMarker before scanned
            rw [reached] at stops
            exact (Nat.lt_irrefl _ stops.2.1).elim
          · rw [sameJoined]
            exact stateBefore
    obtain ⟨row, selectedRun, selectedStep, selectedEdge, selectedFin, selectedGap⟩ := selected
    let changed : conn.Conn B E := { row with changed := true }
    obtain ⟨owed, timers, textRun, sameTimer, timeWait, persist, idle, wake, keepAck⟩ :=
      text_taken_total_spec iR iM eR eM changed
    let final : conn.Conn B E := { changed with
      incarnation.ack_owed := owed, incarnation.timers := timers,
      incarnation.recv.unacknowledged := core.num.U8.saturating_add changed.recv.unacknowledged 1#u8 }
    have takenHost : TextHostFrame row final := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have takenTimers : TextTimerFrame row final := ⟨rfl, sameTimer, persist, timeWait, idle, wake⟩
    have finalKeep : KeepTextStep row final :=
      ⟨rfl, rfl, rfl, sameTimer, keepAck, selectedStep.sound, by
        change row.recv.next.val ≤ row.recv.edge.val
        rw [selectedEdge]
        exact selectedStep.next, Or.inr (Nat.le_refl _), fun _ => ⟨timeWait, rfl⟩⟩
    refine ⟨decide (capped = offered), final, ?_, selectedStep.keep finalKeep, selectedEdge,
      ?_, selectedGap⟩
    swap
    · intro fresh stays
      obtain ⟨pending, cold, pointer, reports, host, timer, reads⟩ := selectedFin fresh stays
      refine ⟨pending, cold, pointer, reports, host.trans takenHost, timer.trans takenTimers, ?_⟩
      intro noFin backed
      obtain ⟨below, holds, bytesRead, priorAck, unack⟩ := reads noFin backed
      refine ⟨below, holds, bytesRead, keepAck priorAck, ?_⟩
      change core.num.U8.saturating_add row.recv.unacknowledged 1#u8 = _
      rw [unack]
    dsimp only [finHere, writtenRow] at selectedRun
    obtain rfl : finFlag = ((seg.flags &&& arrive.FIN) != 0#u8) :=
      TcpLayerArrive.ok_inj (hadFin.symm.trans (TcpLayerHas.has_eq _ _))
    exact (TcpEffect.take_text_effect iR iM eR eM c seg bytes position _ _).mpr (.new fits
      (.around earlyEmpty finRoomRun (by omega)
        (by rw [TcpEffect.textFrom, toRun, bind_ok]; exact sliceRun) writeRun extendRun
        (newNextValue.trans (congrArg (_ + ·) wide)) selectedRun) textRun)

#print axioms take_text_inorder_kept_open_frame

end ConnText

end TcpLayerTopCloseArriveTextSpec
