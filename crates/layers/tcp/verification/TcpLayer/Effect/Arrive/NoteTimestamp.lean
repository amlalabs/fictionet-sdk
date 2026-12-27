import FictionetLayerTcp
import Library

/-! # `Conn::note_timestamp`, the one place proofs read it

`note_timestamp` records the TSval of a segment with the Timestamps option
as TS.Recent (RFC 7323 section 4.3, and section 5.5 for an idle TS.Recent).
A segment without the option leaves the row as it was. A segment whose
sequence number, lifted to 64 bits from RCV.NXT (`seq::lift_seq`), lies past
Last.ACK.sent leaves it too. Otherwise TSval is taken (`noted`: TS.Recent and
the time it was taken, the row's clock) when it is not older than TS.Recent
(`seq::le32`), or when TS.Recent has been idle (`seq::sub0` of the row's
clock and the time it was taken) longer than `TS_IDLE_LIMIT_MS`; else the
row is kept.

`note_timestamp_effect` states a run as `NoteTimestampRun`. It is the only
proof that unfolds `arrive.Conn.note_timestamp`. A proof that has a run reads
it with `cases (note_timestamp_effect …).mp run`; one that needs a run builds
it with `(note_timestamp_effect …).mpr (.ctor …)`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with TSval `value` taken as TS.Recent at the row's clock. -/
def noted (row : conn.Conn B E) (value : U32) : conn.Conn B E :=
  { row with incarnation := { row.incarnation with
      ts_recent := value,
      recv_cold := { row.incarnation.recv_cold with ts_recent_at := row.now } } }

/-- A run of `note_timestamp` on `row` for the segment `seg`. -/
inductive NoteTimestampRun (row : conn.Conn B E) (seg : arrive.Seg) : conn.Conn B E → Prop
  /-- No Timestamps option: kept. -/
  | noStamp (absent : seg.stamps = Option.none) : NoteTimestampRun row seg row
  /-- The segment lies past Last.ACK.sent: kept. -/
  | past {value echo : U32} {position : U64}
      (stamp : seg.stamps = some (value, echo))
      (liftSeq : seq.lift_seq row.incarnation.recv.next seg.seq = ok position)
      (past : row.incarnation.last_ack_sent < position) :
      NoteTimestampRun row seg row
  /-- TSval not older than TS.Recent: taken. -/
  | newer {value echo : U32} {position : U64}
      (stamp : seg.stamps = some (value, echo))
      (liftSeq : seq.lift_seq row.incarnation.recv.next seg.seq = ok position)
      (covers : position ≤ row.incarnation.last_ack_sent)
      (le32 : seq.le32 row.incarnation.ts_recent value = ok true) :
      NoteTimestampRun row seg (noted row value)
  /-- TSval older than TS.Recent, but TS.Recent idle past the limit: taken. -/
  | idle {value echo : U32} {position elapsed bound : U64}
      (stamp : seg.stamps = some (value, echo))
      (liftSeq : seq.lift_seq row.incarnation.recv.next seg.seq = ok position)
      (covers : position ≤ row.incarnation.last_ack_sent)
      (le32 : seq.le32 row.incarnation.ts_recent value = ok false)
      (sub0 : seq.sub0 row.now row.incarnation.recv_cold.ts_recent_at = ok elapsed)
      (limit : arrive.TS_IDLE_LIMIT_MS = ok bound)
      (over : bound < elapsed) :
      NoteTimestampRun row seg (noted row value)
  /-- TSval older than TS.Recent, TS.Recent not idle past the limit: kept. -/
  | older {value echo : U32} {position elapsed bound : U64}
      (stamp : seg.stamps = some (value, echo))
      (liftSeq : seq.lift_seq row.incarnation.recv.next seg.seq = ok position)
      (covers : position ≤ row.incarnation.last_ack_sent)
      (le32 : seq.le32 row.incarnation.ts_recent value = ok false)
      (sub0 : seq.sub0 row.now row.incarnation.recv_cold.ts_recent_at = ok elapsed)
      (limit : arrive.TS_IDLE_LIMIT_MS = ok bound)
      (within : elapsed ≤ bound) :
      NoteTimestampRun row seg row

theorem note_timestamp_to_run {row row' : conn.Conn B E} {seg : arrive.Seg}
    (h : arrive.Conn.note_timestamp iR iM eR eM row seg = ok row') :
    NoteTimestampRun row seg row' := by
  unfold arrive.Conn.note_timestamp at h
  cases stamp : seg.stamps with
  | none =>
    simp only [stamp] at h
    rw [← Library.ok_inj h]
    exact .noStamp stamp
  | some p =>
    obtain ⟨value, echo⟩ := p
    simp only [stamp] at h
    obtain ⟨position, liftSeq, h⟩ := Library.bind_ok_inv h
    split at h
    · rename_i covers
      obtain ⟨newer, le32, h⟩ := Library.bind_ok_inv h
      cases newer
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨elapsed, sub0, h⟩ := Library.bind_ok_inv h
        obtain ⟨bound, lim, h⟩ := Library.bind_ok_inv h
        split at h
        · rename_i over
          rw [← Library.ok_inj h]
          exact .idle stamp liftSeq covers le32 sub0 lim over
        · rename_i within
          rw [← Library.ok_inj h]
          exact .older stamp liftSeq covers le32 sub0 lim (Nat.le_of_not_lt within)
      · simp only [↓reduceIte] at h
        rw [← Library.ok_inj h]
        exact .newer stamp liftSeq covers le32
    · rename_i past
      rw [← Library.ok_inj h]
      exact .past stamp liftSeq (Nat.lt_of_not_le past)

theorem note_timestamp_of_run {row row' : conn.Conn B E} {seg : arrive.Seg}
    (run : NoteTimestampRun row seg row') :
    arrive.Conn.note_timestamp iR iM eR eM row seg = ok row' := by
  unfold arrive.Conn.note_timestamp
  match run with
  | .noStamp (absent := absent) => simp only [absent]
  | .past (position := position) (stamp := stamp) (liftSeq := liftSeq) (past := past) =>
    have outside : ¬ (position ≤ row.incarnation.last_ack_sent) := Nat.not_le_of_gt past
    simp only [stamp, uncurry_apply_pair, liftSeq, bind_ok, outside, ↓reduceIte]
  | .newer (stamp := stamp) (liftSeq := liftSeq) (covers := covers) (le32 := le32) =>
    simp only [stamp, uncurry_apply_pair, liftSeq, bind_ok, covers, ↓reduceIte, le32]
    rfl
  | .idle (stamp := stamp) (liftSeq := liftSeq) (covers := covers) (le32 := le32)
      (sub0 := sub0) (limit := lim) (over := over) =>
    simp only [stamp, uncurry_apply_pair, liftSeq, bind_ok, covers, ↓reduceIte, le32, Bool.false_eq_true, sub0,
      lim, gt_iff_lt, over]
    rfl
  | .older (elapsed := elapsed) (bound := bound) (stamp := stamp) (liftSeq := liftSeq)
      (covers := covers) (le32 := le32) (sub0 := sub0) (limit := lim) (within := within) =>
    have notOver : ¬ (bound < elapsed) := Nat.not_lt_of_le within
    simp only [stamp, uncurry_apply_pair, liftSeq, bind_ok, covers, ↓reduceIte, le32, Bool.false_eq_true, sub0,
      lim, gt_iff_lt, notOver]

/-- The effect lemma of `Conn::note_timestamp`. -/
theorem note_timestamp_effect (row : conn.Conn B E) (seg : arrive.Seg) (row' : conn.Conn B E) :
    arrive.Conn.note_timestamp iR iM eR eM row seg = ok row' ↔ NoteTimestampRun row seg row' :=
  ⟨note_timestamp_to_run iR iM eR eM, note_timestamp_of_run iR iM eR eM⟩

/-- A run changes only TS.Recent and the time it was taken. -/
theorem NoteTimestampRun.frame {row row' : conn.Conn B E} {seg : arrive.Seg}
    (run : NoteTimestampRun row seg row') :
    row' = { row with incarnation := { row.incarnation with
      ts_recent := row'.incarnation.ts_recent,
      recv_cold := { row.incarnation.recv_cold with
        ts_recent_at := row'.incarnation.recv_cold.ts_recent_at } } } := by
  cases run <;> rfl

end TcpEffect
