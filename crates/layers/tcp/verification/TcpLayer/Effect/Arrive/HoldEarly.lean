import FictionetLayerTcp
import Library

/-! # `Conn::hold_early`, the one place proofs read it

Text that came ahead of RCV.NXT. The ACK is owed at once (RFC 5681 section
4.2: "an immediate duplicate ACK"), on the row `owing self`. The segment lies
`offset` past RCV.NXT; at most `limit` octets past RCV.NXT are held, the least
of the receive window, the buffer's room and the octets up to a kept FIN
(`HoldLimit`). A segment at or past the limit holds nothing (`past`). Else
`count` of its octets are held (`HoldCount`):

* on an empty run table the run is added and the octets written at their
  place (`firstUnplaced` when the table has no place, `first`);
* on a table with runs, when the segment fits (a place is free, or it touches
  a run it merges with), the octets no run covers are written and the run is
  added (`joinUnplaced`, `join`);
* on a table with runs where the segment does not fit, nothing is held
  (`refused`): every place is taken and the segment touches no run.

When a run is added at `idx`, it is `early_last` and its start is the most
recent first SACK block (`record_sack_recent`), and the cold mask is
refreshed.

`hold_early_effect` states a run as `HoldEarlyRun`. It is the only proof that
unfolds `arrive.Conn.hold_early`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with the ACK owed. -/
abbrev owing (self : conn.Conn B E) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with ack_owed := true } }

/-- A segment at `position` lies `offset` past RCV.NXT, and at most `limit`
octets past RCV.NXT are held: the least of the window, the room and the
octets up to a kept FIN. -/
inductive HoldLimit (self : conn.Conn B E) (position : U64) : U64 → U64 → Prop
  | mk {offset window room least finRoom limit : U64}
      (pastNext : position - self.incarnation.recv.next = ok offset)
      (receiveWindow : conn.Conn.receive_window iR iM eR eM (owing self) = ok window)
      (bufferRoom : conn.Conn.room iR iM eR eM (owing self) = ok room)
      (windowOrRoom : seq.min64 window room = ok least)
      (upToFin : arrive.Conn.fin_room iR iM eR eM (owing self) = ok finRoom)
      (leastOfAll : seq.min64 least finRoom = ok limit) :
      HoldLimit self position offset limit

/-- Of `text` octets `offset` past RCV.NXT, `count` are held: as many as fit
under `limit`. -/
inductive HoldCount (text : Usize) (offset limit : U64) : U64 → Prop
  | mk {rest count : U64}
      (underLimit : limit - offset = ok rest)
      (fits : seq.min64 (UScalar.cast .U64 text) rest = ok count) :
      HoldCount text offset limit count

/-- What a run of `hold_early` did to the row. -/
inductive HoldEarlyRun (self : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8)
    (position : U64) : conn.Conn B E → Prop
  /-- The segment starts at or past the limit: nothing is held. -/
  | past {offset limit : U64}
      (limit_ : HoldLimit iR iM eR eM self position offset limit)
      (atOrPast : offset ≥ limit) :
      HoldEarlyRun self at_ text bytes position (owing self)
  /-- An empty table with no place: nothing is held. -/
  | firstUnplaced {offset limit count stop : U64} {r : assemble.Runs E}
      (limit_ : HoldLimit iR iM eR eM self position offset limit)
      (inside : ¬ offset ≥ limit)
      (count_ : HoldCount text offset limit count)
      (empty : self.early.len = 0#usize)
      (runEnd : position + count = ok stop)
      (add : assemble.Runs.add_at eR eM self.early position stop = ok (none, r)) :
      HoldEarlyRun self at_ text bytes position { owing self with early := r }
  /-- An empty table: the run is added at `idx` and the octets written. -/
  | first {offset limit count stop : U64} {r : assemble.Runs E} {idx : Usize}
      {rows : Slice assemble.Run} {run : assemble.Run} {self1 self' : conn.Conn B E}
      {textEnd : Usize} {held : Slice U8} {buffer : ring.Ring B}
      (limit_ : HoldLimit iR iM eR eM self position offset limit)
      (inside : ¬ offset ≥ limit)
      (count_ : HoldCount text offset limit count)
      (empty : self.early.len = 0#usize)
      (runEnd : position + count = ok stop)
      (add : assemble.Runs.add_at eR eM self.early position stop = ok (some idx, r))
      (asRef : eR.as_ref r.rows = ok rows)
      (index : Slice.index_usize rows idx = ok run)
      (record : arrive.Conn.record_sack_recent iR iM eR eM
        { self with
          incarnation := { self.incarnation with
            ack_owed := true
            recv_cold := { self.incarnation.recv_cold with early_last := idx } }
          early := r } run.start run.«end» = ok self1)
      (heldEnd : at_ + UScalar.cast .Usize count = ok textEnd)
      (slice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := at_, «end» := textEnd } = ok held)
      (write : ring.Ring.write_at iR iM self1.recv_buffer (UScalar.cast .Usize offset) held =
        ok buffer)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM { self1 with recv_buffer := buffer } =
        ok self') :
      HoldEarlyRun self at_ text bytes position self'
  /-- Runs are held and the segment does not fit: nothing is held. -/
  | refused {offset limit count stop : U64}
      (limit_ : HoldLimit iR iM eR eM self position offset limit)
      (inside : ¬ offset ≥ limit)
      (count_ : HoldCount text offset limit count)
      (some_ : self.early.len ≠ 0#usize)
      (runEnd : position + count = ok stop)
      (refuse : assemble.Runs.fits eR eM self.early position stop = ok false) :
      HoldEarlyRun self at_ text bytes position (owing self)
  /-- Runs are held and the segment fits; the octets no run covers are
  written, and the table has no place for the run. -/
  | joinUnplaced {offset limit count stop : U64} {r : assemble.Runs E}
      {textEnd : Usize} {held : Slice U8} {self1 : conn.Conn B E}
      (limit_ : HoldLimit iR iM eR eM self position offset limit)
      (inside : ¬ offset ≥ limit)
      (count_ : HoldCount text offset limit count)
      (some_ : self.early.len ≠ 0#usize)
      (runEnd : position + count = ok stop)
      (fit : assemble.Runs.fits eR eM self.early position stop = ok true)
      (heldEnd : at_ + UScalar.cast .Usize count = ok textEnd)
      (slice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := at_, «end» := textEnd } = ok held)
      (write : arrive.Conn.write_uncovered iR iM eR eM (owing self) position held = ok self1)
      (add : assemble.Runs.add_at eR eM self1.early position stop = ok (none, r)) :
      HoldEarlyRun self at_ text bytes position { self1 with early := r }
  /-- Runs are held and the segment fits: the octets no run covers are
  written and the run is added at `idx`. -/
  | join {offset limit count stop : U64} {r : assemble.Runs E} {idx : Usize}
      {rows : Slice assemble.Run} {run : assemble.Run} {self1 self2 self' : conn.Conn B E}
      {textEnd : Usize} {held : Slice U8}
      (limit_ : HoldLimit iR iM eR eM self position offset limit)
      (inside : ¬ offset ≥ limit)
      (count_ : HoldCount text offset limit count)
      (some_ : self.early.len ≠ 0#usize)
      (runEnd : position + count = ok stop)
      (fit : assemble.Runs.fits eR eM self.early position stop = ok true)
      (heldEnd : at_ + UScalar.cast .Usize count = ok textEnd)
      (slice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := at_, «end» := textEnd } = ok held)
      (write : arrive.Conn.write_uncovered iR iM eR eM (owing self) position held = ok self1)
      (add : assemble.Runs.add_at eR eM self1.early position stop = ok (some idx, r))
      (asRef : eR.as_ref r.rows = ok rows)
      (index : Slice.index_usize rows idx = ok run)
      (record : arrive.Conn.record_sack_recent iR iM eR eM
        { self1 with
          incarnation := { self1.incarnation with
            recv_cold := { self1.incarnation.recv_cold with early_last := idx } }
          early := r } run.start run.«end» = ok self2)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM self2 = ok self') :
      HoldEarlyRun self at_ text bytes position self'

open Library (bind_ok_inv ok_inj)

theorem hold_early_to_run {self c' : conn.Conn B E} {at_ text : Usize} {bytes : Slice U8}
    {position : U64}
    (h : arrive.Conn.hold_early iR iM eR eM self at_ text bytes position = ok c') :
    HoldEarlyRun iR iM eR eM self at_ text bytes position c' := by
  unfold arrive.Conn.hold_early at h
  obtain ⟨offset, pastNext, h⟩ := bind_ok_inv h
  obtain ⟨window, receiveWindow, h⟩ := bind_ok_inv h
  obtain ⟨room, bufferRoom, h⟩ := bind_ok_inv h
  obtain ⟨least, windowOrRoom, h⟩ := bind_ok_inv h
  obtain ⟨finRoom, upToFin, h⟩ := bind_ok_inv h
  obtain ⟨limit, leastOfAll, h⟩ := bind_ok_inv h
  have limit_ : HoldLimit iR iM eR eM self position offset limit :=
    .mk pastNext receiveWindow bufferRoom windowOrRoom upToFin leastOfAll
  split at h
  · rename_i atOrPast
    cases ok_inj h
    exact .past limit_ atOrPast
  · rename_i inside
    simp only [lift, bind_ok] at h
    obtain ⟨rest, underLimit, h⟩ := bind_ok_inv h
    obtain ⟨count, fits, h⟩ := bind_ok_inv h
    have count_ : HoldCount text offset limit count := .mk underLimit fits
    split at h
    · rename_i empty
      obtain ⟨stop, runEnd, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, r⟩, add, h⟩ := bind_ok_inv h
      cases o with
      | none =>
        cases ok_inj h
        exact .firstUnplaced limit_ inside count_ empty runEnd add
      | some idx =>
        obtain ⟨rows, asRef, h⟩ := bind_ok_inv h
        obtain ⟨run, index, h⟩ := bind_ok_inv h
        obtain ⟨self1, record, h⟩ := bind_ok_inv h
        obtain ⟨textEnd, heldEnd, h⟩ := bind_ok_inv h
        obtain ⟨held, slice, h⟩ := bind_ok_inv h
        obtain ⟨buffer, write, refresh⟩ := bind_ok_inv h
        exact .first limit_ inside count_ empty runEnd add asRef index record heldEnd slice write
          refresh
    · rename_i some_
      obtain ⟨stop, runEnd, h⟩ := bind_ok_inv h
      obtain ⟨fit, fitRun, h⟩ := bind_ok_inv h
      split at h
      · rename_i yes
        subst yes
        obtain ⟨textEnd, heldEnd, h⟩ := bind_ok_inv h
        obtain ⟨held, slice, h⟩ := bind_ok_inv h
        obtain ⟨self1, write, h⟩ := bind_ok_inv h
        obtain ⟨⟨o, r⟩, add, h⟩ := bind_ok_inv h
        cases o with
        | none =>
          cases ok_inj h
          exact .joinUnplaced limit_ inside count_ some_ runEnd fitRun heldEnd slice write add
        | some idx =>
          obtain ⟨rows, asRef, h⟩ := bind_ok_inv h
          obtain ⟨run, index, h⟩ := bind_ok_inv h
          obtain ⟨self2, record, refresh⟩ := bind_ok_inv h
          exact .join limit_ inside count_ some_ runEnd fitRun heldEnd slice write add asRef index
            record refresh
      · rename_i no
        cases ok_inj h
        have refuse : assemble.Runs.fits eR eM self.early position stop = ok false := by
          rw [fitRun]; cases fit <;> simp_all
        exact .refused limit_ inside count_ some_ runEnd refuse

theorem hold_early_of_run {self c' : conn.Conn B E} {at_ text : Usize} {bytes : Slice U8}
    {position : U64}
    (run : HoldEarlyRun iR iM eR eM self at_ text bytes position c') :
    arrive.Conn.hold_early iR iM eR eM self at_ text bytes position = ok c' := by
  unfold arrive.Conn.hold_early
  match run with
  | .past (limit_ := limit_) (atOrPast := atOrPast) .. =>
    match limit_ with
    | .mk (pastNext := pastNext) (receiveWindow := receiveWindow) (bufferRoom := bufferRoom)
        (windowOrRoom := windowOrRoom) (upToFin := upToFin) (leastOfAll := leastOfAll) .. =>
      simp only [pastNext, receiveWindow, bufferRoom, windowOrRoom, upToFin, leastOfAll, bind_ok,
        atOrPast, ↓reduceIte, owing]
  | .firstUnplaced (limit_ := limit_) (inside := inside) (count_ := count_) (empty := empty)
      (runEnd := runEnd) (add := add) .. =>
    match limit_, count_ with
    | .mk (pastNext := pastNext) (receiveWindow := receiveWindow) (bufferRoom := bufferRoom)
        (windowOrRoom := windowOrRoom) (upToFin := upToFin) (leastOfAll := leastOfAll) ..,
      .mk (underLimit := underLimit) (fits := fits) .. =>
      simp only [pastNext, receiveWindow, bufferRoom, windowOrRoom, upToFin, leastOfAll, bind_ok,
        inside, ↓reduceIte, lift, underLimit, fits, eq_true empty, runEnd, add]
      all_goals rfl
  | .first (limit_ := limit_) (inside := inside) (count_ := count_) (empty := empty)
      (runEnd := runEnd) (add := add) (asRef := asRef) (index := index) (record := record)
      (heldEnd := heldEnd) (slice := slice) (write := write) (refresh := refresh) .. =>
    match limit_, count_ with
    | .mk (pastNext := pastNext) (receiveWindow := receiveWindow) (bufferRoom := bufferRoom)
        (windowOrRoom := windowOrRoom) (upToFin := upToFin) (leastOfAll := leastOfAll) ..,
      .mk (underLimit := underLimit) (fits := fits) .. =>
      simp only [pastNext, receiveWindow, bufferRoom, windowOrRoom, upToFin, leastOfAll, bind_ok,
        inside, ↓reduceIte, lift, underLimit, fits, eq_true empty, runEnd]
      rw [add, Library.bind_ok_pair]
      simp only [asRef, index, bind_ok]
      erw [record, bind_ok]
      simp only [heldEnd, slice, write, refresh, bind_ok]
  | .refused (limit_ := limit_) (inside := inside) (count_ := count_) (some_ := some_)
      (runEnd := runEnd) (refuse := refuse) .. =>
    match limit_, count_ with
    | .mk (pastNext := pastNext) (receiveWindow := receiveWindow) (bufferRoom := bufferRoom)
        (windowOrRoom := windowOrRoom) (upToFin := upToFin) (leastOfAll := leastOfAll) ..,
      .mk (underLimit := underLimit) (fits := fits) .. =>
      simp only [pastNext, receiveWindow, bufferRoom, windowOrRoom, upToFin, leastOfAll, bind_ok,
        inside, ↓reduceIte, lift, underLimit, fits, some_, runEnd, refuse, Bool.false_eq_true,
        owing]
  | .joinUnplaced (limit_ := limit_) (inside := inside) (count_ := count_) (some_ := some_)
      (runEnd := runEnd) (fit := fit) (heldEnd := heldEnd) (slice := slice) (write := write)
      (add := add) .. =>
    match limit_, count_ with
    | .mk (pastNext := pastNext) (receiveWindow := receiveWindow) (bufferRoom := bufferRoom)
        (windowOrRoom := windowOrRoom) (upToFin := upToFin) (leastOfAll := leastOfAll) ..,
      .mk (underLimit := underLimit) (fits := fits) .. =>
      simp only [pastNext, receiveWindow, bufferRoom, windowOrRoom, upToFin, leastOfAll, bind_ok,
        inside, ↓reduceIte, lift, underLimit, fits, some_, runEnd, fit, heldEnd, slice,
        write, add]
      all_goals rfl
  | .join (limit_ := limit_) (inside := inside) (count_ := count_) (some_ := some_)
      (runEnd := runEnd) (fit := fit) (heldEnd := heldEnd) (slice := slice) (write := write)
      (add := add) (asRef := asRef) (index := index) (record := record) (refresh := refresh) .. =>
    match limit_, count_ with
    | .mk (pastNext := pastNext) (receiveWindow := receiveWindow) (bufferRoom := bufferRoom)
        (windowOrRoom := windowOrRoom) (upToFin := upToFin) (leastOfAll := leastOfAll) ..,
      .mk (underLimit := underLimit) (fits := fits) .. =>
      simp only [pastNext, receiveWindow, bufferRoom, windowOrRoom, upToFin, leastOfAll, bind_ok,
        inside, ↓reduceIte, lift, underLimit, fits, some_, runEnd, fit, heldEnd, slice, write]
      rw [add, Library.bind_ok_pair]
      simp only [asRef, index, bind_ok]
      erw [record, bind_ok]
      exact refresh

/-- `hold_early`, stated once: a run answers `c'` exactly when `HoldEarlyRun` says so. -/
theorem hold_early_effect (self : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8)
    (position : U64) (c' : conn.Conn B E) :
    arrive.Conn.hold_early iR iM eR eM self at_ text bytes position = ok c' ↔
      HoldEarlyRun iR iM eR eM self at_ text bytes position c' :=
  ⟨hold_early_to_run iR iM eR eM, hold_early_of_run iR iM eR eM⟩

end TcpEffect
