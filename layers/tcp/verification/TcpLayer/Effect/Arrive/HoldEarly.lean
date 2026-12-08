import FictionetLayerTcp.Groups.arrive_Conn_write_uncovered_loop
import TcpLayer.Effect.Arrive.EvictHighestRun
import TcpLayer.Effect.Seq.Min64
import Library

/-! # `Conn::hold_early`, the one place proofs read it

`Conn::hold_early self at text bytes position` marks `ack_owed := true` and
tries to store the out-of-order segment `bytes[at..at + text]` at `position`:

1. Computes `offset := position - RCV.NXT` and `limit := min (min receive_window
   room) fin_room` (`HoldEarlyBounds`).
2. If `limit ≤ offset`, returns the ack-marked row unchanged (`at_limit`).
3. Otherwise computes `rem := limit - offset` and `count := min text rem`:
   - When `self.early.len = 0`: inserts `[position, position + count)` via
     `assemble.Runs.add_at`. If `add_at` returns `none`, returns the ack-marked
     row with the updated `early` (`empty_full`). If it returns `some idx`,
     sets `recv_cold.early_last := idx`, calls `record_sack_recent`, writes
     `bytes[at..at + count]` to `recv_buffer` at `offset`, and calls
     `refresh_cold_mask` (`empty_added`).
   - When `self.early.len ≠ 0`: writes uncovered octets via `write_uncovered`,
     then inserts `[position, position + count)` via `HoldEarlyInsert` (trying
     `add_at`, and if it returns `none`, calling `evict_highest_run` and
     retrying `add_at`). If insertion still yields `none`, returns the
     resulting row with updated `early` (`nonempty_full`). If it yields
     `some idx`, sets `recv_cold.early_last := idx`, calls
     `record_sack_recent`, and calls `refresh_cold_mask` (`nonempty_added`).

`hold_early_effect` states a run as `HoldEarlyRun`. This is the only file that
unfolds `arrive.Conn.hold_early`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Connection with `ack_owed` marked `true`. -/
def holdEarlyAckRow (self : conn.Conn B E) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with ack_owed := true } }

/-- Connection with `early` and `recv_cold.early_last` updated before
`record_sack_recent`. -/
def holdEarlyRecordRow (row : conn.Conn B E) (early : assemble.Runs E) (idx : Usize) :
    conn.Conn B E :=
  { row with
    incarnation :=
      { row.incarnation with
        recv_cold := { row.incarnation.recv_cold with early_last := idx } },
    early := early }

/-- Effective early-hold limit from `receive_window`, `room`, and `fin_room`. -/
def holdEarlyLimit (window room finRoom : U64) : U64 :=
  lesser (lesser window room) finRoom

/-- Number of octets copied from the segment when `offset < limit`. -/
def holdEarlyCount (text : Usize) (rem : U64) : U64 :=
  lesser (UScalar.cast .U64 text) rem

/-- Offset and effective receive-buffer limit computed at the start of `hold_early`. -/
structure HoldEarlyBounds (self : conn.Conn B E) (position offset window room finRoom : U64) :
    Prop where
  /-- `position - RCV.NXT` succeeds with `offset`. -/
  offset_ok : position - self.incarnation.recv.next = ok offset
  /-- `Conn::receive_window` succeeds with `window`. -/
  window_ok : conn.Conn.receive_window iR iM eR eM (holdEarlyAckRow self) = ok window
  /-- `Conn::room` succeeds with `room`. -/
  room_ok : conn.Conn.room iR iM eR eM (holdEarlyAckRow self) = ok room
  /-- `Conn::fin_room` succeeds with `finRoom`. -/
  fin_room_ok : arrive.Conn.fin_room iR iM eR eM (holdEarlyAckRow self) = ok finRoom

/-- Every evaluation of `HoldEarlyBounds` yields the same four values. -/
theorem HoldEarlyBounds.det {self : conn.Conn B E}
    {position offset1 offset2 window1 window2 room1 room2 finRoom1 finRoom2 : U64}
    (h1 : HoldEarlyBounds iR iM eR eM self position offset1 window1 room1 finRoom1)
    (h2 : HoldEarlyBounds iR iM eR eM self position offset2 window2 room2 finRoom2) :
    offset1 = offset2 ∧ window1 = window2 ∧ room1 = room2 ∧ finRoom1 = finRoom2 := by
  rcases h1 with ⟨hoff1, hwin1, hrm1, hfrm1⟩
  rcases h2 with ⟨hoff2, hwin2, hrm2, hfrm2⟩
  exact ⟨Library.ok_inj (hoff1.symm.trans hoff2),
    Library.ok_inj (hwin1.symm.trans hwin2),
    Library.ok_inj (hrm1.symm.trans hrm2),
    Library.ok_inj (hfrm1.symm.trans hfrm2)⟩

/-- Inserting `[position, endPos)` into a non-empty early queue: either `add_at`
returns `some idx` directly, or it returns `none`, evicts the highest run via
`evict_highest_run`, and retries `add_at`. -/
inductive HoldEarlyInsert (self1 : conn.Conn B E) (position endPos : U64) :
    conn.Conn B E → Option Usize → assemble.Runs E → Prop
  /-- First `add_at` succeeded with index `idx`. -/
  | direct {idx : Usize} {r : assemble.Runs E}
      (add_ok : assemble.Runs.add_at eR eM self1.early position endPos = ok (some idx, r)) :
      HoldEarlyInsert self1 position endPos self1 (some idx) r
  /-- First `add_at` returned `none`: evicts the highest run and retries `add_at`. -/
  | evicted {r1 r2 : assemble.Runs E} {self2 : conn.Conn B E} {added : Option Usize}
      (add1_ok : assemble.Runs.add_at eR eM self1.early position endPos = ok (none, r1))
      (evict_ok : arrive.Conn.evict_highest_run iR iM eR eM { self1 with early := r1 } = ok self2)
      (add2_ok : assemble.Runs.add_at eR eM self2.early position endPos = ok (added, r2)) :
      HoldEarlyInsert self1 position endPos self2 added r2

/-- Insertion only changes the early queue and its retained FIN. -/
theorem HoldEarlyInsert.row_eq {self out : conn.Conn B E} {position endPos : U64}
    {added : Option Usize} {runs : assemble.Runs E}
    (run : HoldEarlyInsert iR iM eR eM self position endPos out added runs) :
    ∃ queue fin, out = { self with early := queue, incarnation.recv_cold.early_fin := fin } := by
  cases run with
  | direct => exact ⟨_, _, rfl⟩
  | evicted _ evict _ =>
    cases evict_highest_run_to_run iR iM eR eM evict <;> exact ⟨_, _, rfl⟩

/-- Every run of `HoldEarlyInsert` produces the same connection, optional index,
and early queue. -/
theorem HoldEarlyInsert.det {self1 : conn.Conn B E} {position endPos : U64}
    {self2a self2b : conn.Conn B E} {addedA addedB : Option Usize} {rA rB : assemble.Runs E}
    (h1 : HoldEarlyInsert iR iM eR eM self1 position endPos self2a addedA rA)
    (h2 : HoldEarlyInsert iR iM eR eM self1 position endPos self2b addedB rB) :
    self2a = self2b ∧ addedA = addedB ∧ rA = rB := by
  match h1, h2 with
  | .direct (add_ok := ha1), .direct (add_ok := ha2) =>
    obtain ⟨hsome, rfl⟩ := Library.ok_pair_inj (ha1.symm.trans ha2)
    cases hsome
    exact ⟨rfl, rfl, rfl⟩
  | .direct (add_ok := ha1), .evicted (add1_ok := ha2) .. =>
    obtain ⟨hnone, _⟩ := Library.ok_pair_inj (ha1.symm.trans ha2)
    cases hnone
  | .evicted (add1_ok := ha1) .., .direct (add_ok := ha2) =>
    obtain ⟨hnone, _⟩ := Library.ok_pair_inj (ha1.symm.trans ha2)
    cases hnone
  | .evicted (add1_ok := ha11) (evict_ok := he1) (add2_ok := ha21),
    .evicted (add1_ok := ha12) (evict_ok := he2) (add2_ok := ha22) =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (ha11.symm.trans ha12)
    cases Library.ok_inj (he1.symm.trans he2)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ha21.symm.trans ha22)
    exact ⟨rfl, rfl, rfl⟩

/-- What a run of `arrive.Conn.hold_early` produces. -/
inductive HoldEarlyRun (self : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8)
    (position : U64) : conn.Conn B E → Prop
  /-- `offset ≥ limit`: marks `ack_owed` and leaves everything else unchanged. -/
  | at_limit {offset window room finRoom : U64}
      (bounds : HoldEarlyBounds iR iM eR eM self position offset window room finRoom)
      (reached : holdEarlyLimit window room finRoom ≤ offset) :
      HoldEarlyRun self at_ text bytes position (holdEarlyAckRow self)
  /-- `offset < limit` and `early` was empty, but `add_at` returned `none`:
  marks `ack_owed` and updates `early`. -/
  | empty_full {offset window room finRoom rem endPos : U64} {early1 : assemble.Runs E}
      (bounds : HoldEarlyBounds iR iM eR eM self position offset window room finRoom)
      (below : offset < holdEarlyLimit window room finRoom)
      (rem_ok : holdEarlyLimit window room finRoom - offset = ok rem)
      (empty : self.early.len = 0#usize)
      (end_ok : position + holdEarlyCount text rem = ok endPos)
      (add_ok : assemble.Runs.add_at eR eM self.early position endPos = ok (none, early1)) :
      HoldEarlyRun self at_ text bytes position { holdEarlyAckRow self with early := early1 }
  /-- `offset < limit` and `early` was empty, and `add_at` returned `some idx`:
  records SACK history, writes `bytes[at..at + count]` into `recv_buffer`, and
  refreshes the cold mask. -/
  | empty_added {offset window room finRoom rem endPos : U64}
      {idx atEnd : Usize} {early1 : assemble.Runs E}
      {runs : Slice assemble.Run} {run : assemble.Run}
      {self1 out : conn.Conn B E} {slice : Slice U8} {recvBuf1 : ring.Ring B}
      (bounds : HoldEarlyBounds iR iM eR eM self position offset window room finRoom)
      (below : offset < holdEarlyLimit window room finRoom)
      (rem_ok : holdEarlyLimit window room finRoom - offset = ok rem)
      (empty : self.early.len = 0#usize)
      (end_ok : position + holdEarlyCount text rem = ok endPos)
      (add_ok : assemble.Runs.add_at eR eM self.early position endPos = ok (some idx, early1))
      (as_ref_ok : eR.as_ref early1.rows = ok runs)
      (index_ok : Slice.index_usize runs idx = ok run)
      (record_ok : arrive.Conn.record_sack_recent iR iM eR eM
        (holdEarlyRecordRow (holdEarlyAckRow self) early1 idx) run.start run.«end» = ok self1)
      (at_end_ok : at_ + UScalar.cast .Usize (holdEarlyCount text rem) = ok atEnd)
      (slice_ok : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := at_, «end» := atEnd } = ok slice)
      (write_ok : ring.Ring.write_at iR iM self1.recv_buffer
        (UScalar.cast .Usize offset) slice = ok recvBuf1)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        { self1 with recv_buffer := recvBuf1 } = ok out) :
      HoldEarlyRun self at_ text bytes position out
  /-- `offset < limit` and `early` was non-empty, `write_uncovered` ran, and
  insertion still yielded `none` after eviction: returns `{ self2 with early := early2 }`. -/
  | nonempty_full {offset window room finRoom rem endPos : U64} {atEnd : Usize}
      {slice : Slice U8} {self1 self2 : conn.Conn B E} {early2 : assemble.Runs E}
      (bounds : HoldEarlyBounds iR iM eR eM self position offset window room finRoom)
      (below : offset < holdEarlyLimit window room finRoom)
      (rem_ok : holdEarlyLimit window room finRoom - offset = ok rem)
      (nonempty : self.early.len ≠ 0#usize)
      (at_end_ok : at_ + UScalar.cast .Usize (holdEarlyCount text rem) = ok atEnd)
      (slice_ok : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := at_, «end» := atEnd } = ok slice)
      (write_uncovered_ok : arrive.Conn.write_uncovered iR iM eR eM
        (holdEarlyAckRow self) position slice = ok self1)
      (end_ok : position + holdEarlyCount text rem = ok endPos)
      (insert : HoldEarlyInsert iR iM eR eM self1 position endPos self2 none early2) :
      HoldEarlyRun self at_ text bytes position { self2 with early := early2 }
  /-- `offset < limit` and `early` was non-empty, `write_uncovered` ran, and
  insertion succeeded at `idx`: records SACK history and refreshes the cold mask. -/
  | nonempty_added {offset window room finRoom rem endPos : U64} {atEnd idx : Usize}
      {slice : Slice U8} {self1 self2 self3 out : conn.Conn B E}
      {early2 : assemble.Runs E} {runs : Slice assemble.Run} {run : assemble.Run}
      (bounds : HoldEarlyBounds iR iM eR eM self position offset window room finRoom)
      (below : offset < holdEarlyLimit window room finRoom)
      (rem_ok : holdEarlyLimit window room finRoom - offset = ok rem)
      (nonempty : self.early.len ≠ 0#usize)
      (at_end_ok : at_ + UScalar.cast .Usize (holdEarlyCount text rem) = ok atEnd)
      (slice_ok : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := at_, «end» := atEnd } = ok slice)
      (write_uncovered_ok : arrive.Conn.write_uncovered iR iM eR eM
        (holdEarlyAckRow self) position slice = ok self1)
      (end_ok : position + holdEarlyCount text rem = ok endPos)
      (insert : HoldEarlyInsert iR iM eR eM self1 position endPos self2 (some idx) early2)
      (as_ref_ok : eR.as_ref early2.rows = ok runs)
      (index_ok : Slice.index_usize runs idx = ok run)
      (record_ok : arrive.Conn.record_sack_recent iR iM eR eM
        (holdEarlyRecordRow self2 early2 idx) run.start run.«end» = ok self3)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM self3 = ok out) :
      HoldEarlyRun self at_ text bytes position out

private theorem record_ack_row_eq (self : conn.Conn B E) (early : assemble.Runs E) (idx : Usize) :
    { self with
      incarnation :=
        { self.incarnation with
          ack_owed := true,
          recv_cold := { self.incarnation.recv_cold with early_last := idx } },
      early := early } =
      holdEarlyRecordRow (holdEarlyAckRow self) early idx := by
  cases self; rfl

private def insertBody (self1 : conn.Conn B E) (position endPos : U64) :
    Result (conn.Conn B E × Option Usize × assemble.Runs E) := do
  let (o, r) ← assemble.Runs.add_at eR eM self1.early position endPos
  match o with
  | none =>
    let self2 ← arrive.Conn.evict_highest_run iR iM eR eM { self1 with early := r }
    let (added1, r2) ← assemble.Runs.add_at eR eM self2.early position endPos
    ok (self2, added1, r2)
  | some idx =>
    ok (self1, some idx, r)

private def finishNonemptyBody (self2 : conn.Conn B E) (added : Option Usize)
    (r : assemble.Runs E) : Result (conn.Conn B E) :=
  match added with
  | none => ok { self2 with early := r }
  | some idx => do
    let s ← eR.as_ref r.rows
    let run ← Slice.index_usize s idx
    let self3 ← arrive.Conn.record_sack_recent iR iM eR eM
      (holdEarlyRecordRow self2 r idx) run.start run.«end»
    conn.Conn.refresh_cold_mask iR iM eR eM self3

private theorem finish_eta_eq (row : conn.Conn B E) (added : Option Usize) (r : assemble.Runs E) :
    (match added with
    | none =>
      ok
        {
          incarnation := row.incarnation,
          recovery_exit := row.recovery_exit,
          settings := row.settings,
          next_rtt_config := row.next_rtt_config,
          orphaned := row.orphaned,
          owes := row.owes,
          changed := row.changed,
          now := row.now,
          bound := row.bound,
          reset := row.reset,
          generation := row.generation,
          reports := row.reports,
          reopen := row.reopen,
          sacked := row.sacked,
          send_buffer := row.send_buffer,
          recv_buffer := row.recv_buffer,
          early := r
        }
    | some idx => do
      let s2 ← eR.as_ref r.rows
      let run ← Slice.index_usize s2 idx
      let self2 ←
        arrive.Conn.record_sack_recent iR iM eR eM
          {
            incarnation :=
              { row.incarnation with
                recv_cold := { row.incarnation.recv_cold with early_last := idx } },
            recovery_exit := row.recovery_exit,
            settings := row.settings,
            next_rtt_config := row.next_rtt_config,
            orphaned := row.orphaned,
            owes := row.owes,
            changed := row.changed,
            now := row.now,
            bound := row.bound,
            reset := row.reset,
            generation := row.generation,
            reports := row.reports,
            reopen := row.reopen,
            sacked := row.sacked,
            send_buffer := row.send_buffer,
            recv_buffer := row.recv_buffer,
            early := r
          } run.start run.«end»
      conn.Conn.refresh_cold_mask iR iM eR eM self2) =
    finishNonemptyBody iR iM eR eM row added r := by
  unfold finishNonemptyBody
  cases added <;> cases row <;> rfl

private theorem nonempty_tail_eq (self1 : conn.Conn B E) (position endPos : U64) :
    (do
      let (o, r) ← assemble.Runs.add_at eR eM self1.early position endPos
      let (i6, o1, s1, tc, owner, b, b1, i7, b2, r1, i8, r2, rs, r3, r4, r5, r6, added) ←
        match o with
        | none =>
          do
          let self2 ← arrive.Conn.evict_highest_run iR iM eR eM { self1 with early := r }
          let (added1, r7) ← assemble.Runs.add_at eR eM self2.early position endPos
          ok (self2.incarnation, self2.recovery_exit, self2.settings, self2.next_rtt_config, self2.orphaned,
            self2.owes, self2.changed, self2.now, self2.bound, self2.reset,
            self2.generation, self2.reports, self2.reopen, self2.sacked,
            self2.send_buffer, self2.recv_buffer, r7, added1)
        | some _ =>
          ok (self1.incarnation, self1.recovery_exit, self1.settings, self1.next_rtt_config, self1.orphaned,
            self1.owes, self1.changed, self1.now, self1.bound, self1.reset,
            self1.generation, self1.reports, self1.reopen, self1.sacked,
            self1.send_buffer, self1.recv_buffer, r, o)
      match added with
      | none =>
        ok
          {
            incarnation := i6,
            recovery_exit := o1,
            settings := s1,
            next_rtt_config := tc,
            orphaned := owner,
            owes := b,
            changed := b1,
            now := i7,
            bound := b2,
            reset := r1,
            generation := i8,
            reports := r2,
            reopen := rs,
            sacked := r3,
            send_buffer := r4,
            recv_buffer := r5,
            early := r6
          }
      | some idx =>
        let s2 ← eR.as_ref r6.rows
        let run ← Slice.index_usize s2 idx
        let self2 ←
          arrive.Conn.record_sack_recent iR iM eR eM
            {
              incarnation :=
                { i6 with recv_cold := { i6.recv_cold with early_last := idx } },
              recovery_exit := o1,
              settings := s1,
              next_rtt_config := tc,
              orphaned := owner,
              owes := b,
              changed := b1,
              now := i7,
              bound := b2,
              reset := r1,
              generation := i8,
              reports := r2,
              reopen := rs,
              sacked := r3,
              send_buffer := r4,
              recv_buffer := r5,
              early := r6
            } run.start run.«end»
        conn.Conn.refresh_cold_mask iR iM eR eM self2) =
    (do
      let (self2, added, r) ← insertBody iR iM eR eM self1 position endPos
      finishNonemptyBody iR iM eR eM self2 added r) := by
  unfold insertBody
  simp only [bind_tc_eq]
  rw [Std.bind_assoc]
  refine congrArg (fun k => Std.bind (assemble.Runs.add_at eR eM self1.early position endPos) k)
    (funext fun p => ?_)
  rcases p with ⟨o, r⟩
  simp only [uncurry_apply_pair]
  cases o with
  | none =>
    conv_lhs => rw [Std.bind_assoc]
    conv_rhs => rw [Std.bind_assoc]
    refine congrArg (fun k => Std.bind
      (arrive.Conn.evict_highest_run iR iM eR eM { self1 with early := r }) k)
      (funext fun self2 => ?_)
    conv_lhs => rw [Std.bind_assoc]
    conv_rhs => rw [Std.bind_assoc]
    refine congrArg (fun k => Std.bind
      (assemble.Runs.add_at eR eM self2.early position endPos) k)
      (funext fun q => ?_)
    rcases q with ⟨added1, r7⟩
    simp only [bind_ok, uncurry_apply_pair]
    exact finish_eta_eq iR iM eR eM self2 added1 r7
  | some idx =>
    simp only [bind_ok, uncurry_apply_pair]
    exact finish_eta_eq iR iM eR eM self1 (some idx) r

private theorem insertBody_to_run {self1 : conn.Conn B E} {position endPos : U64}
    {self2 : conn.Conn B E} {added : Option Usize} {r : assemble.Runs E}
    (h : insertBody iR iM eR eM self1 position endPos = ok (self2, added, r)) :
    HoldEarlyInsert iR iM eR eM self1 position endPos self2 added r := by
  unfold insertBody at h
  obtain ⟨o, r1, hadd1, h⟩ := Library.bind_pair_ok_inv h
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨self2', hevict, h⟩ := Library.bind_ok_inv h
    obtain ⟨added1, r2, hadd2, h⟩ := Library.bind_pair_ok_inv h
    obtain ⟨rfl, hrest⟩ := Library.ok_pair_inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
    exact .evicted hadd1 hevict hadd2
  | some idx =>
    dsimp only at h
    obtain ⟨rfl, hrest⟩ := Library.ok_pair_inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
    exact .direct hadd1

private theorem insertBody_of_run {self1 : conn.Conn B E} {position endPos : U64}
    {self2 : conn.Conn B E} {added : Option Usize} {r : assemble.Runs E}
    (h : HoldEarlyInsert iR iM eR eM self1 position endPos self2 added r) :
    insertBody iR iM eR eM self1 position endPos = ok (self2, added, r) := by
  unfold insertBody
  cases h with
  | direct add_ok =>
    simp only [add_ok, bind_ok, uncurry_apply_pair]
  | evicted add1_ok evict_ok add2_ok =>
    simp only [add1_ok, bind_ok, uncurry_apply_pair, evict_ok, add2_ok]

/-- Forward direction of `hold_early_effect`. -/
theorem hold_early_to_run {self out : conn.Conn B E} {at_ text : Usize}
    {bytes : Slice U8} {position : U64}
    (h : arrive.Conn.hold_early iR iM eR eM self at_ text bytes position = ok out) :
    HoldEarlyRun iR iM eR eM self at_ text bytes position out := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨offset, hoffset, h⟩ := Library.bind_ok_inv h
  obtain ⟨window, hwindow, h⟩ := Library.bind_ok_inv h
  obtain ⟨room, hroom, h⟩ := Library.bind_ok_inv h
  rw [min64_eq, bind_ok] at h
  obtain ⟨finRoom, hfinRoom, h⟩ := Library.bind_ok_inv h
  rw [min64_eq, bind_ok] at h
  let bounds : HoldEarlyBounds iR iM eR eM self position offset window room finRoom :=
    ⟨hoffset, hwindow, hroom, hfinRoom⟩
  by_cases hge : holdEarlyLimit window room finRoom ≤ offset
  · have hge' : offset >= lesser (lesser window room) finRoom := hge
    simp only [hge', ↓reduceIte] at h
    cases Library.ok_inj h
    exact .at_limit bounds hge
  · have hbelow : offset < holdEarlyLimit window room finRoom := Nat.lt_of_not_le hge
    have hnot : ¬ (offset >= lesser (lesser window room) finRoom) := hge
    simp only [hnot, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨rem, hrem, h⟩ := Library.bind_ok_inv h
    rw [min64_eq, bind_ok] at h
    by_cases hempty : self.early.len = 0#usize
    · simp only [hempty, ↓reduceIte] at h
      obtain ⟨endPos, hendPos, h⟩ := Library.bind_ok_inv h
      obtain ⟨o, early1, hadd, h⟩ := Library.bind_pair_ok_inv h
      cases o with
      | none =>
        dsimp only at h
        cases Library.ok_inj h
        exact .empty_full bounds hbelow hrem hempty hendPos hadd
      | some idx =>
        dsimp only at h
        obtain ⟨runs, has_ref, h⟩ := Library.bind_ok_inv h
        obtain ⟨run, hidx, h⟩ := Library.bind_ok_inv h
        obtain ⟨self1, hrec, h⟩ := Library.bind_ok_inv h
        obtain ⟨atEnd, hatEnd, h⟩ := Library.bind_ok_inv h
        obtain ⟨slice, hslice, h⟩ := Library.bind_ok_inv h
        obtain ⟨recvBuf1, hwrite, hrefresh⟩ := Library.bind_ok_inv h
        exact .empty_added bounds hbelow hrem hempty hendPos hadd has_ref hidx hrec
          hatEnd hslice hwrite hrefresh
    · simp only [hempty, ↓reduceIte] at h
      obtain ⟨atEnd, hatEnd, h⟩ := Library.bind_ok_inv h
      obtain ⟨slice, hslice, h⟩ := Library.bind_ok_inv h
      obtain ⟨self1, hwu, h⟩ := Library.bind_ok_inv h
      obtain ⟨endPos, hendPos, h⟩ := Library.bind_ok_inv h
      have htail := (nonempty_tail_eq iR iM eR eM self1 position endPos).symm.trans h
      obtain ⟨⟨self2, added, early2⟩, hins, hfin'⟩ := Library.bind_ok_inv htail
      have hfin : finishNonemptyBody iR iM eR eM self2 added early2 = ok out := hfin'
      have hinsert := insertBody_to_run iR iM eR eM hins
      cases added with
      | none =>
        simp only [finishNonemptyBody] at hfin
        cases Library.ok_inj hfin
        exact .nonempty_full bounds hbelow hrem hempty hatEnd hslice hwu hendPos hinsert
      | some idx =>
        simp only [finishNonemptyBody] at hfin
        obtain ⟨runs, has_ref, hfin⟩ := Library.bind_ok_inv hfin
        obtain ⟨run, hidx, hfin⟩ := Library.bind_ok_inv hfin
        obtain ⟨self3, hrec, hrefresh⟩ := Library.bind_ok_inv hfin
        exact .nonempty_added bounds hbelow hrem hempty hatEnd hslice hwu hendPos hinsert
          has_ref hidx hrec hrefresh

private theorem hold_early_nonempty_eq {self self1 : conn.Conn B E}
    {at_ text atEnd : Usize} {bytes : Slice U8} {position : U64}
    {offset window room finRoom rem endPos : U64} {slice : Slice U8}
    (bounds : HoldEarlyBounds iR iM eR eM self position offset window room finRoom)
    (below : offset < holdEarlyLimit window room finRoom)
    (rem_ok : holdEarlyLimit window room finRoom - offset = ok rem)
    (nonempty : self.early.len ≠ 0#usize)
    (at_end_ok : at_ + UScalar.cast .Usize (holdEarlyCount text rem) = ok atEnd)
    (slice_ok : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
      { start := at_, «end» := atEnd } = ok slice)
    (write_uncovered_ok : arrive.Conn.write_uncovered iR iM eR eM
      (holdEarlyAckRow self) position slice = ok self1)
    (end_ok : position + holdEarlyCount text rem = ok endPos) :
    arrive.Conn.hold_early iR iM eR eM self at_ text bytes position =
      (do
        let (self2, added, r) ← insertBody iR iM eR eM self1 position endPos
        finishNonemptyBody iR iM eR eM self2 added r) := by
  unfold arrive.Conn.hold_early
  rcases bounds with ⟨hoff, hwin, hrm, hfrm⟩
  simp only [holdEarlyAckRow] at hwin hrm hfrm write_uncovered_ok
  have hnot : ¬ (offset >= holdEarlyLimit window room finRoom) := Nat.not_le_of_gt below
  simp only [holdEarlyLimit] at hnot rem_ok
  simp only [holdEarlyCount] at at_end_ok end_ok
  have hne : ¬ (self.early.len = 0#usize) := nonempty
  simp only [hoff, bind_ok, hwin, hrm, min64_eq, hfrm, hnot, ↓reduceIte, lift,
    rem_ok, hne]
  rw [at_end_ok]; simp only [bind_ok]
  rw [slice_ok]; simp only [bind_ok]
  rw [write_uncovered_ok]; simp only [bind_ok]
  rw [end_ok]; simp only [bind_ok]
  exact nonempty_tail_eq iR iM eR eM self1 position endPos

/-- Backward direction of `hold_early_effect`. -/
theorem hold_early_of_run {self out : conn.Conn B E} {at_ text : Usize}
    {bytes : Slice U8} {position : U64}
    (run : HoldEarlyRun iR iM eR eM self at_ text bytes position out) :
    arrive.Conn.hold_early iR iM eR eM self at_ text bytes position = ok out := by
  match run with
  | .at_limit (offset := offset) (window := window) (room := room) (finRoom := finRoom)
      bounds reached =>
    unfold arrive.Conn.hold_early
    rcases bounds with ⟨hoff, hwin, hrm, hfrm⟩
    simp only [holdEarlyAckRow] at hwin hrm hfrm
    have hge : offset >= lesser (lesser window room) finRoom := reached
    simp only [hoff, bind_ok, hwin, hrm, min64_eq, hfrm, hge, ↓reduceIte]
    rfl
  | .empty_full (offset := offset) (window := window) (room := room) (finRoom := finRoom)
      (rem := rem) (endPos := endPos) (early1 := early1)
      bounds below rem_ok empty end_ok add_ok =>
    unfold arrive.Conn.hold_early
    rcases bounds with ⟨hoff, hwin, hrm, hfrm⟩
    simp only [holdEarlyAckRow] at hwin hrm hfrm
    have hnot : ¬ (offset >= holdEarlyLimit window room finRoom) := Nat.not_le_of_gt below
    simp only [holdEarlyLimit] at hnot rem_ok
    simp only [holdEarlyCount] at end_ok
    simp only [hoff, bind_ok, hwin, hrm, min64_eq, hfrm, hnot, ↓reduceIte, lift,
      rem_ok, empty, end_ok, add_ok, uncurry_apply_pair]
    rfl
  | .empty_added (offset := offset) (window := window) (room := room) (finRoom := finRoom)
      (rem := rem) (endPos := endPos) (idx := idx) (atEnd := atEnd)
      (early1 := early1) (runs := runs) (run := run) (self1 := self1)
      (slice := slice) (recvBuf1 := recvBuf1)
      bounds below rem_ok empty end_ok add_ok as_ref_ok index_ok record_ok
      at_end_ok slice_ok write_ok refresh_ok =>
    unfold arrive.Conn.hold_early
    rcases bounds with ⟨hoff, hwin, hrm, hfrm⟩
    simp only [holdEarlyAckRow] at hwin hrm hfrm
    have hnot : ¬ (offset >= holdEarlyLimit window room finRoom) := Nat.not_le_of_gt below
    simp only [holdEarlyLimit] at hnot rem_ok
    simp only [holdEarlyCount] at end_ok at_end_ok
    have hrec :
        arrive.Conn.record_sack_recent iR iM eR eM
          { self with
            incarnation :=
              { self.incarnation with
                ack_owed := true,
                recv_cold := { self.incarnation.recv_cold with early_last := idx } },
            early := early1 } run.start run.«end» = ok self1 := by
      rw [record_ack_row_eq]
      exact record_ok
    simp only [hoff, bind_ok, hwin, hrm, min64_eq, hfrm, hnot, ↓reduceIte, lift,
      rem_ok, empty, end_ok, add_ok, uncurry_apply_pair, as_ref_ok, index_ok, hrec,
      at_end_ok, slice_ok, write_ok, refresh_ok]
  | .nonempty_full (offset := offset) (window := window) (room := room) (finRoom := finRoom)
      (rem := rem) (endPos := endPos) (atEnd := atEnd) (slice := slice)
      (self1 := self1) (self2 := self2) (early2 := early2)
      bounds below rem_ok nonempty at_end_ok slice_ok write_uncovered_ok end_ok insert =>
    rw [hold_early_nonempty_eq iR iM eR eM bounds below rem_ok nonempty at_end_ok slice_ok
      write_uncovered_ok end_ok, insertBody_of_run iR iM eR eM insert]
    simp only [bind_ok, uncurry_apply_pair, finishNonemptyBody]
  | .nonempty_added (offset := offset) (window := window) (room := room) (finRoom := finRoom)
      (rem := rem) (endPos := endPos) (atEnd := atEnd) (idx := idx) (slice := slice)
      (self1 := self1) (self2 := self2) (self3 := self3) (early2 := early2)
      (runs := runs) (run := run)
      bounds below rem_ok nonempty at_end_ok slice_ok write_uncovered_ok end_ok
      insert as_ref_ok index_ok record_ok refresh_ok =>
    rw [hold_early_nonempty_eq iR iM eR eM bounds below rem_ok nonempty at_end_ok slice_ok
      write_uncovered_ok end_ok, insertBody_of_run iR iM eR eM insert]
    simp only [bind_ok, uncurry_apply_pair, finishNonemptyBody, as_ref_ok, index_ok,
      record_ok, refresh_ok]

/-- `arrive.Conn.hold_early` succeeds with `out` iff `HoldEarlyRun` holds. -/
theorem hold_early_effect (self : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8)
    (position : U64) (out : conn.Conn B E) :
    arrive.Conn.hold_early iR iM eR eM self at_ text bytes position = ok out ↔
      HoldEarlyRun iR iM eR eM self at_ text bytes position out :=
  ⟨hold_early_to_run iR iM eR eM, hold_early_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.hold_early` produces the same connection. -/
theorem HoldEarlyRun.det {self out1 out2 : conn.Conn B E} {at_ text : Usize}
    {bytes : Slice U8} {position : U64}
    (h1 : HoldEarlyRun iR iM eR eM self at_ text bytes position out1)
    (h2 : HoldEarlyRun iR iM eR eM self at_ text bytes position out2) :
    out1 = out2 :=
  Library.ok_inj ((hold_early_of_run iR iM eR eM h1).symm.trans
    (hold_early_of_run iR iM eR eM h2))

end TcpEffect
