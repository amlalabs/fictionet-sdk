import TcpLayerTopCloseArriveAckSyncSpec
import TcpLayerTopDataRunsMem
import TcpLayerTopCloseArriveTextSpecFinFrame
import TcpLayerTopCloseArriveTextSpecHoldEarly

/-! # TcpLayerTopCloseArriveTextSpec: take_text reaching a backed FIN -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec TcpLayerTopCloseArriveAckSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The native early-run branch caps its text count at the stored FIN. The
capped count is a valid slice index and never exceeds the offered count. -/
theorem take_text_fin_cap_readback {A : Type} (c : conn.Conn B E) (count : Usize)
    (tail : Usize → Result A) :
    ∃ capped, (do
      let wide ← lift (UScalar.cast .U64 count)
      let room ← arrive.Conn.fin_room iR iM eR eM c
      let minimum ← seq.min64 wide room
      let capped ← lift (UScalar.cast .Usize minimum)
      tail capped) = tail capped ∧
      capped.val = min count.val (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
        c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) := by
  obtain ⟨room, roomRun, roomValue⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM c
  obtain ⟨minimum, minRun, minValue⟩ := seq_min64_total (UScalar.cast .U64 count) room
  rw [cast_u64_usize] at minValue
  let capped := UScalar.cast .Usize minimum
  have capValue : capped.val = minimum.val := by
    dsimp only [capped]
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have bounded : count.val < 2 ^ UScalarTy.Usize.numBits := by simpa using count.hBounds
    have le : minimum.val ≤ count.val := by rw [minValue]; exact Nat.min_le_left _ _
    exact Nat.lt_of_le_of_lt le bounded
  refine ⟨capped, ?_, ?_⟩
  · simp only [lift, bind_ok, roomRun, minRun, capped]
  · rw [capValue, minValue, roomValue]

/-- The receive ring when the last text before a stored peer FIN has been
joined. The FIN itself occupies no ring byte. -/
def BackedFinReceiveBytes {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c beforeFin : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64) : Prop :=
  let board := TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len
  RingWf lwB beforeFin.recv_buffer ∧
  (lwB.view beforeFin.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
  beforeFin.recv_buffer.start = c.recv_buffer.start ∧
  beforeFin.recv_buffer.len.val = c.recv_buffer.len.val + (c.recv_cold.early_fin.val - c.recv.next.val) ∧
  (∀ q, c.recv.next.val ≤ q → q < c.recv_cold.early_fin.val →
    inBoard board q ∨
      (max position.val c.recv.next.val ≤ q ∧ q < min (position.val + seg.text.val) c.recv.edge.val)) ∧
  (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB beforeFin.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
  (∀ k, k < c.recv_cold.early_fin.val - c.recv.next.val →
    let q := c.recv.next.val + k
    ringByteAt lwB beforeFin.recv_buffer (c.recv_buffer.len.val + k) =
      if inBoard board q then ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)
      else UInt8.ofNat (bytes.val.getD (seg.at.val + (q - position.val)) 0#u8).val)

theorem keptFin_copy_bounds {position base text edge cap q : Nat}
    (inOrder : position ≤ base) (left : base ≤ q)
    (textFits : cap ≤ text - (base - position)) (windowFits : cap ≤ edge - base)
    (copied : q < base + cap) :
    max position base ≤ q ∧ q < min (position + text) edge := by
  omega

theorem keptFin_source_index {position base text offset cap k : Nat}
    (inOrder : position ≤ base) (textFits : cap ≤ text - (base - position)) (copied : k < cap) :
    base + k - position = (base - position) + k ∧
      offset + (base + k - position) < offset + text := by
  omega

/-- A non-FIN arrival supplying new text at RCV.NXT consumes a stored FIN
when its capped text reaches the start or interior of the backing run. -/
theorem take_text_reaches_backed_fin_with_bytes (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64) (lo : Nat)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (inOrder : position.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - position.val < seg.text.val)
    (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min (seg.text.val - (c.recv.next.val - position.val)) (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (whole : Bool) (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, final) ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
      BackedFinReceiveBytes lwB lwE c beforeFin seg bytes position ∧
      final.recv_buffer = afterFin.recv_buffer ∧ final.early = afterFin.early ∧
      beforeFin.recv.fin = false ∧
      beforeFin.recv.edge = c.recv.edge ∧ beforeFin.recv.irs = c.recv.irs ∧
      final.recv.edge = afterFin.recv.edge ∧ final.recv.irs = afterFin.recv.irs ∧
      final.state = afterFin.state ∧
      (c.state = .Established → final.ack_owed = true) ∧
      beforeFin.congestion = c.congestion ∧ final.send = afterFin.send ∧
      final.congestion = afterFin.congestion ∧
      beforeFin = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := beforeFin.cold_mask
        incarnation.recv := { c.recv with next := beforeFin.recv.next },
        recv_buffer := beforeFin.recv_buffer, early := beforeFin.early } ∧
      (lwE.view beforeFin.early.rows).length = (lwE.view c.early.rows).length ∧
      ∃ (ao : Bool) (tm : conn.Timers),
        final = { afterFin with
          changed := true, incarnation.ack_owed := ao, incarnation.timers := tm,
          incarnation.recv := { afterFin.recv with
            unacknowledged := core.num.U8.saturating_add afterFin.recv.unacknowledged 1#u8 } } ∧
        tm.retransmit = afterFin.timers.retransmit ∧ tm.time_wait = afterFin.timers.time_wait ∧
        tm.persist = afterFin.timers.persist ∧ tm.idle = afterFin.timers.idle ∧
        (tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
         tm = afterFin.timers) := by
  have finAhead : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
  have finInside : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
  have early : c.early.len ≠ 0#usize := by
    intro empty
    obtain ⟨run, member, _⟩ := backed
    have emptyLength : c.early.len.val = 0 := by rw [empty]; rfl
    simp [TcpLayerSackInv.boardOf, emptyLength] at member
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
  obtain ⟨limited, limitRun, limitValue⟩ := seq_min64_total (UScalar.cast .U64 offered) window
  obtain ⟨space, spaceRun, spaceValue⟩ := conn_room_total iR iM eR eM lwB c ringWf
  obtain ⟨roomLimited, roomRun, roomValue⟩ := seq_min64_total limited space
  rw [cast_u64_usize, offeredLen, windowValue] at limitValue
  rw [limitValue, spaceValue] at roomValue
  let count := UScalar.cast .Usize roomLimited
  have countValue : count.val = roomLimited.val := by
    dsimp only [count]
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have capacity := slice_len_lt_usize_bits (lwB.view c.recv_buffer.storage)
    omega
  obtain ⟨finRoom, finRoomRun, finRoomValue⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM c
  change finRoom.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
    c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at finRoomValue
  rw [ite_eq_left_of_eq_true _ _ (eq_true finAhead)] at finRoomValue
  obtain ⟨cappedWide, capRun, capValue⟩ := seq_min64_total (UScalar.cast .U64 count) finRoom
  rw [cast_u64_usize, countValue, roomValue, finRoomValue] at capValue
  let capped := UScalar.cast .Usize cappedWide
  have cappedValue : capped.val = cappedWide.val := by
    dsimp only [capped]
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have capacity := slice_len_lt_usize_bits (lwB.view c.recv_buffer.storage)
    omega
  have maxBytes := usize_max_ge_slice_len bytes
  obtain ⟨from_, fromRun, fromValue⟩ := add_ok seg.at skipped (by omega)
  obtain ⟨to_, toRun, toValue⟩ := add_ok from_ capped (by omega)
  obtain ⟨text, sliceRun, sliceContents, sliceLen⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := from_, «end» := to_ } bytes
      (by change from_.val ≤ to_.val; omega)
      (by change to_.val ≤ bytes.length; omega))
  dsimp only at sliceContents sliceLen
  let high := min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
  have highLe : high ≤ seq.LIMIT.val := (Nat.le_min.mp (Nat.le_refl high)).1.trans edge
  have starts : c.recv.next.val ≤ high :=
    Nat.le_min.mpr ⟨finAhead.trans finInside.le, Nat.le_add_right _ _⟩
  obtain ⟨writtenRow0, writeRun0, writtenEq, writtenWf, writtenCapacity, writtenStart,
    writtenLen, _, oldBytes, uncoveredBytes⟩ :=
    TcpLayerTopDataRunsMem.arrive_write_uncovered_bytes_spec lwB lwE c c.recv.next text lo high
      ringWf runs (Nat.le_refl _) (by omega) (by
        have limitValue : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
        have maxValue : U64.max = 2 ^ 64 - 1 := by
          rw [U64.max_def]
          simp only [U64.numBits, UScalarTy.numBits]
        have limit : seq.LIMIT.val ≤ U64.max := by rw [limitValue, maxValue]; decide
        exact (show c.recv.next.val + text.length ≤ seq.LIMIT.val by omega).trans limit)
  let written := writtenRow0.recv_buffer
  have writeRun : arrive.Conn.write_uncovered iR iM eR eM c c.recv.next text =
      ok { c with recv_buffer := written } := writeRun0.trans (congrArg ok writtenEq)
  obtain ⟨extended, extendRun, extendStorage, extendStart, extendLen, extendWf⟩ :=
    ring_extend_total_spec iR iM lwB written capped writtenWf (by
      change capped.val ≤ (lwB.view writtenRow0.recv_buffer.storage).length - writtenRow0.recv_buffer.len.val
      rw [writtenCapacity, writtenLen]
      omega)
  have wide : (UScalar.cast .U64 capped).val = capped.val := cast_u64_usize capped
  obtain ⟨newNext, newNextRun, newNextValue⟩ := add_ok c.recv.next (UScalar.cast .U64 capped) (by
    have limitVal : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    rw [u64_max_eq, wide]
    omega)
  let writtenRow : conn.Conn B E := { c with incarnation.recv.next := newNext, recv_buffer := extended }
  have nextBelow : newNext.val ≤ high := by dsimp only [high]; omega
  have fits : high - newNext.val ≤ (lwB.view extended.storage).length - extended.len.val := by
    rw [extendStorage, writtenCapacity, extendLen, writtenLen]
    dsimp only [high]
    omega
  have backed' : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧ run.1 ≤ newNext.val ∧ newNext.val ≤ run.2 := by
    obtain ⟨run, member, right, left⟩ := backed
    refine ⟨run, member, right, ?_, ?_⟩
    · rw [newNextValue, wide, cappedValue, capValue]
      exact left
    · rw [right, newNextValue, wide, cappedValue, capValue]
      exact (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans
        (Nat.add_sub_of_le finAhead).le
  obtain ⟨remaining, reached⟩ :=
    TcpLayerTopDataRunsMem.assemble_runs_reaches_stored_fin lwE c.early newNext
      c.recv_cold.early_fin lo high runs backed'
  obtain ⟨beforeFin, afterFin, joined, finRun, stored, joinedLen, beforeEdge, beforeFresh, state, sender, now,
    finNext, done, _, _, joinedWf, joinedStorage, joinedStart, joinedCoverage, beforeIrs,
    beforeCong, beforeShape, beforeRows⟩ :=
    arrive_join_held_fin_at_reached lwB lwE writtenRow lo high extendWf runs
      nextBelow fits reached (by change c.recv_cold.early_fin.val < c.recv.edge.val; exact finInside)
      edge fresh
  let changed : conn.Conn B E := { afterFin with changed := true }
  obtain ⟨owed, timers, textRun, takenRt, takenTw, takenPersist, takenIdle, takenWake, keepsAck⟩ :=
    text_taken_total_spec iR iM eR eM changed
  let final : conn.Conn B E := { changed with
    incarnation.ack_owed := owed, incarnation.timers := timers,
    incarnation.recv := { changed.recv with
      unacknowledged := core.num.U8.saturating_add changed.recv.unacknowledged 1#u8 } }
  have finAck : afterFin.ack_owed = true :=
    TcpLayerArrive.arrive_fin_ack_owed iR iM eR eM beforeFin afterFin finRun
  have reachedAt : beforeFin.recv.next = c.recv_cold.early_fin := stored
  have writtenLen' : written.len.val = c.recv_buffer.len.val := congrArg UScalar.val writtenLen
  have extendedLen : extended.len.val = c.recv_buffer.len.val + capped.val := by
    rw [extendLen, writtenLen']
  have cappedAtFin : capped.val ≤ c.recv_cold.early_fin.val - c.recv.next.val := by
    rw [cappedValue, capValue]
    exact Nat.min_le_right _ _
  have nextValue : newNext.val = c.recv.next.val + capped.val :=
    newNextValue.trans (congrArg (c.recv.next.val + ·) wide)
  have composedLen : beforeFin.recv_buffer.len.val =
      c.recv_buffer.len.val + (c.recv_cold.early_fin.val - c.recv.next.val) := by as_aux_lemma =>
    change beforeFin.recv_buffer.len.val =
      extended.len.val + (c.recv_cold.early_fin.val - newNext.val) at joinedLen
    rw [joinedLen, extendedLen, nextValue, Nat.add_assoc, ← Nat.sub_sub, Nat.add_sub_of_le cappedAtFin]
  have ringOrigin (k : Nat) :
      ringByteAt lwB beforeFin.recv_buffer k = ringByteAt lwB writtenRow0.recv_buffer k := by as_aux_lemma =>
    change beforeFin.recv_buffer.storage = extended.storage at joinedStorage
    change beforeFin.recv_buffer.start = extended.start at joinedStart
    simp only [ringByteAt, joinedStorage, joinedStart, extendStorage, extendStart, written]
  have capText : capped.val ≤ seg.text.val - (c.recv.next.val - position.val) := by
    rw [cappedValue, capValue]
    exact (Nat.min_le_left _ _).trans ((Nat.min_le_left _ _).trans (Nat.min_le_left _ _))
  have capWindow : capped.val ≤ c.recv.edge.val - c.recv.next.val := by
    rw [cappedValue, capValue]
    exact (Nat.min_le_left _ _).trans ((Nat.min_le_left _ _).trans (Nat.min_le_right _ _))
  have coverage : ∀ q, c.recv.next.val ≤ q → q < c.recv_cold.early_fin.val →
      inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q ∨
        (max position.val c.recv.next.val ≤ q ∧ q < min (position.val + seg.text.val) c.recv.edge.val) := by as_aux_lemma =>
    intro q left right
    by_cases copied : q < newNext.val
    · right
      rw [nextValue] at copied
      exact keptFin_copy_bounds inOrder left capText capWindow copied
    · left
      exact joinedCoverage q (Nat.le_of_not_gt copied) (by rwa [reachedAt])
  have finishFits : c.recv_cold.early_fin.val ≤ high := by
    obtain ⟨run, member, ending, _⟩ := backed
    rw [← ending]
    exact (runs.within run member).2
  have ringBytes : BackedFinReceiveBytes lwB lwE c beforeFin seg bytes position := by as_aux_lemma =>
    refine ⟨joinedWf, ?_, ?_, composedLen, coverage, ?_, ?_⟩
    · change beforeFin.recv_buffer.storage = extended.storage at joinedStorage
      rw [joinedStorage, extendStorage]
      exact writtenCapacity
    · change beforeFin.recv_buffer.start = extended.start at joinedStart
      rw [joinedStart, extendStart]
      exact writtenStart
    · intro k hk
      rw [ringOrigin]
      exact oldBytes k hk
    · intro k hk
      dsimp only
      have finishCapacity : c.recv_cold.early_fin.val ≤
          c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) :=
        finishFits.trans (Nat.min_le_right _ _)
      have available : k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
        have upper := Nat.sub_le_sub_right finishCapacity c.recv.next.val
        rw [Nat.add_sub_cancel_left] at upper
        exact hk.trans_le upper
      rw [ringOrigin, uncoveredBytes k available]
      by_cases held : inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
          (c.recv.next.val + k)
      · have noWrite : ¬ (c.recv.next.val ≤ c.recv.next.val + k ∧
            c.recv.next.val + k < c.recv.next.val + text.length ∧
            ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
              (c.recv.next.val + k)) := fun writing => writing.2.2 held
        rw [ite_eq_right_of_eq_false _ _ (eq_false noWrite),
          ite_eq_left_of_eq_true _ _ (eq_true held)]
      · have copied : c.recv.next.val + k < newNext.val := by
          by_contra beyond
          have beforeMarker : c.recv.next.val + k < beforeFin.recv.next.val := by
            rw [reachedAt, ← Nat.add_sub_of_le finAhead]
            exact Nat.add_lt_add_left hk _
          exact held (joinedCoverage _ (Nat.le_of_not_gt beyond) beforeMarker)
        have copiedIndex : k < capped.val := by
          rw [nextValue] at copied
          exact Nat.lt_of_add_lt_add_left copied
        have textSize : text.length = capped.val := by
          rw [sliceLen, toValue, Nat.add_sub_cancel_left]
        have index : k < text.val.length := by
          change k < text.length
          rwa [textSize]
        obtain ⟨source, sourceBound⟩ := keptFin_source_index (offset := seg.at.val)
          inOrder capText copiedIndex
        have originalIndex : seg.at.val + (c.recv.next.val + k - position.val) < bytes.val.length :=
          sourceBound.trans_le fit
        have sliced : text.val.getD k 0#u8 =
            bytes.val.getD (seg.at.val + (c.recv.next.val + k - position.val)) 0#u8 := by
          rw [List.getD_eq_getElem _ _ index, List.getD_eq_getElem _ _ originalIndex]
          have item : text.val[k]? = bytes.val[seg.at.val + (c.recv.next.val + k - position.val)]? := by
            rw [sliceContents]
            have withinSlice : k < to_.val - from_.val := by
              rw [toValue, Nat.add_sub_cancel_left]
              exact copiedIndex
            simp only [List.slice, List.getElem?_take_of_lt withinSlice, List.getElem?_drop]
            rw [fromValue, skippedValue, source, Nat.add_assoc]
          rw [List.getElem?_eq_getElem index, List.getElem?_eq_getElem originalIndex] at item
          exact Option.some.inj item
        have writtenAt : c.recv.next.val ≤ c.recv.next.val + k ∧
            c.recv.next.val + k < c.recv.next.val + text.length ∧
            ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
              (c.recv.next.val + k) := ⟨Nat.le_add_right _ _, Nat.add_lt_add_left index _, held⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true writtenAt),
          ite_eq_right_of_eq_false _ _ (eq_false held), Nat.add_sub_cancel_left, sliced]
  refine ⟨decide (capped = offered), beforeFin, afterFin, final, ?_,
    finRun, stored, state, sender, now, done, finNext, ringBytes, rfl, rfl, beforeFresh,
    beforeEdge, beforeIrs, rfl, rfl, rfl, fun _ => keepsAck finAck, beforeCong, rfl, rfl,
    beforeShape, beforeRows, owed, timers, rfl, takenRt, takenTw, takenPersist, takenIdle, takenWake⟩
  have notAhead : ¬ position > c.recv.next := by change ¬ c.recv.next.val < position.val; omega
  have notSkipped : ¬ skipped ≥ seg.text := by change ¬ seg.text.val ≤ skipped.val; omega
  have noFlag : ((0#u8) != 0#u8) = false := by decide
  unfold arrive.Conn.take_text
  dsimp only [count] at capRun
  dsimp only [skipped] at notSkipped offerRun fromRun
  dsimp only [capped] at toRun wide newNextRun
  dsimp only [writtenRow] at joined
  simp only [notAhead, ↓reduceIte, difference, bind_ok, lift, notSkipped,
    windowRun, offerRun, limitRun, spaceRun, roomRun, fromRun, early, finRoomRun, capRun,
    toRun, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, sliceRun,
    writeRun, extendRun, newNextRun, arrive_has_spec, noNewFin, noFlag,
    Bool.false_eq_true, Bool.false_and, joined, uncurry_apply_pair, changed, textRun, final, capped]

theorem take_text_reaches_backed_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64) (lo : Nat)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (inOrder : position.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - position.val < seg.text.val)
    (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min (seg.text.val - (c.recv.next.val - position.val)) (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (whole : Bool) (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, final) ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 := by
  obtain ⟨whole, beforeFin, afterFin, final, took, finish, atFin, state, sender, now,
    consumed, next, -⟩ := take_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE c seg bytes position lo
      ringWf runs kept edge fresh inOrder newText noNewFin fit backed
  exact ⟨whole, beforeFin, afterFin, final, took, finish, atFin, state, sender, now, consumed, next⟩

/-- A non-FIN segment at RCV.NXT consumes a stored FIN when its capped
text reaches the start or interior of the FIN's backing run. -/
theorem take_text_with_backed_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (lo : Nat)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (fresh : c.recv.fin = false) (_early : c.early.len ≠ 0#usize)
    (nonempty : seg.text > 0#usize) (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min seg.text.val (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (whole : Bool) (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.take_text iR iM eR eM c seg bytes c.recv.next = ok (whole, final) ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 := by
  refine take_text_reaches_backed_fin iR iM eR eM lwB lwE c seg bytes c.recv.next lo
    ringWf runs kept edge fresh (Nat.le_refl _) ?_ noNewFin fit ?_
  · have text : 0 < seg.text.val := nonempty
    simpa using text
  · simpa using backed

end ConnText

#print axioms take_text_fin_cap_readback

#print axioms take_text_reaches_backed_fin

#print axioms take_text_reaches_backed_fin_with_bytes

#print axioms take_text_with_backed_fin

end TcpLayerTopCloseArriveTextSpec
