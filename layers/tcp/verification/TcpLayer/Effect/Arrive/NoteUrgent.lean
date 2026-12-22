import FictionetLayerTcp.Groups.arrive_Conn_note_urgent
import Library
import TcpLayer.Effect.Conn.RefreshColdMask

/-! # `Conn::note_urgent`, the one place proofs read it

`note_urgent self seg base` reads the urgent pointer of a segment with URG.
It works out how much of RCV.NXT the user has consumed (`consumed`: RCV.NXT
less the octets and the FIN still held) and the pointer the segment carries,
lifted from `base` (`up`). The row's urgent pointer becomes the larger of
`up` and the one it had (`urgentPointer`), and `consumed` is recorded
(`urgentNoted`). If `up` lies past what was consumed and the urgent data is
news (not signaled yet, or a later pointer), the user is told: the reports
carry the urgent mark and how much urgent data remains, and the cold mask is
refreshed (`urgentSignaled`).

`note_urgent_effect` states a run as `NoteUrgentRun`, and `note_urgent_writes`
lists the fields a run may change. Only this file unfolds
`arrive.Conn.note_urgent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row's urgent pointer after `up`: the larger of the two. -/
def urgentPointer (self : conn.Conn B E) (up : U64) : U64 :=
  if up > self.incarnation.recv.urgent then up else self.incarnation.recv.urgent

/-- Whether the urgent data at `up` is news to the user. -/
def urgentFresh (self : conn.Conn B E) (up : U64) : Bool :=
  (¬ self.incarnation.recv_cold.urgent_signaled) || (up > self.incarnation.recv.urgent)

/-- The row with the urgent pointer and `consumed` recorded. -/
def urgentNoted (self : conn.Conn B E) (up consumed : U64) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      recv := { self.incarnation.recv with urgent := urgentPointer self up },
      recv_cold := { self.incarnation.recv_cold with consumed := consumed } } }

/-- The row handed to `refresh_cold_mask` when the user is told of urgent data. -/
def urgentSignaled (self : conn.Conn B E) (up consumed remaining : U64) : conn.Conn B E :=
  { self with
    incarnation := { self.incarnation with
      recv := { self.incarnation.recv with urgent := urgentPointer self up },
      recv_cold := { self.incarnation.recv_cold with consumed := consumed, urgent_signaled := true } },
    reports := { self.reports with urgent := true, urgent_remaining := remaining, pending := true } }

/-- What a run of `arrive.Conn.note_urgent` answers. -/
inductive NoteUrgentRun (self : conn.Conn B E) (seg : arrive.Seg) (base : U64) :
    conn.Conn B E → Prop
  /-- The pointer lies within what was consumed: noted only. -/
  | within {held consumed up : U64}
      (heldOk : UScalar.cast .U64 self.recv_buffer.len +
        UScalar.cast_fromBool .U64 self.incarnation.recv.fin = ok held)
      (consumedOk : seq.sub0 self.incarnation.recv.next held = ok consumed)
      (upOk : seq.lift_seq base (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) = ok up)
      (notPast : ¬ up > consumed) :
      NoteUrgentRun self seg base (urgentNoted self up consumed)
  /-- The pointer lies past what was consumed, but the user knows of it: noted only. -/
  | known {held consumed up : U64}
      (heldOk : UScalar.cast .U64 self.recv_buffer.len +
        UScalar.cast_fromBool .U64 self.incarnation.recv.fin = ok held)
      (consumedOk : seq.sub0 self.incarnation.recv.next held = ok consumed)
      (upOk : seq.lift_seq base (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) = ok up)
      (past : up > consumed)
      (stale : urgentFresh self up = false) :
      NoteUrgentRun self seg base (urgentNoted self up consumed)
  /-- The pointer lies past what was consumed and is news: the user is told. -/
  | signal {held consumed up remaining : U64} {out : conn.Conn B E}
      (heldOk : UScalar.cast .U64 self.recv_buffer.len +
        UScalar.cast_fromBool .U64 self.incarnation.recv.fin = ok held)
      (consumedOk : seq.sub0 self.incarnation.recv.next held = ok consumed)
      (upOk : seq.lift_seq base (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) = ok up)
      (past : up > consumed)
      (fresh : urgentFresh self up = true)
      (remainingOk : urgentPointer self up - consumed = ok remaining)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (urgentSignaled self up consumed remaining) = ok out) :
      NoteUrgentRun self seg base out

private theorem pointer_ok (self : conn.Conn B E) (up : U64) :
    (if up > self.incarnation.recv.urgent then ok up else ok self.incarnation.recv.urgent :
      Result U64) = ok (urgentPointer self up) := by
  unfold urgentPointer
  split <;> rfl

theorem note_urgent_effect (self : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (out : conn.Conn B E) :
    arrive.Conn.note_urgent iR iM eR eM self seg base = ok out ↔
      NoteUrgentRun iR iM eR eM self seg base out := by
  unfold arrive.Conn.note_urgent
  simp only [lift, bind_ok, pointer_ok]
  constructor
  · intro h
    obtain ⟨held, heldOk, h⟩ := Library.bind_ok_inv h
    obtain ⟨consumed, consumedOk, h⟩ := Library.bind_ok_inv h
    obtain ⟨up, upOk, h⟩ := Library.bind_ok_inv h
    by_cases past : up > consumed
    · rw [ite_eq_left past] at h
      cases fresh : urgentFresh self up
      · have stale : ¬ ((¬ self.incarnation.recv_cold.urgent_signaled) ||
            (up > self.incarnation.recv.urgent)) = true := by
          simpa only [urgentFresh, Bool.not_eq_true] using fresh
        rw [ite_eq_right stale] at h
        cases Library.ok_inj h
        exact .known heldOk consumedOk upOk past fresh
      · have news : ((¬ self.incarnation.recv_cold.urgent_signaled) ||
            (up > self.incarnation.recv.urgent)) = true := fresh
        rw [ite_eq_left news] at h
        obtain ⟨remaining, remainingOk, h⟩ := Library.bind_ok_inv h
        exact .signal heldOk consumedOk upOk past fresh remainingOk h
    · rw [ite_eq_right past] at h
      cases Library.ok_inj h
      exact .within heldOk consumedOk upOk past
  · intro run
    cases run with
    | within heldOk consumedOk upOk notPast =>
      simp only [heldOk, consumedOk, upOk, bind_ok, ite_eq_right notPast, urgentNoted]
    | @known held consumed up heldOk consumedOk upOk past stale =>
      have old : ¬ ((¬ self.incarnation.recv_cold.urgent_signaled) ||
          (up > self.incarnation.recv.urgent)) = true := by
        simpa only [urgentFresh, Bool.not_eq_true] using stale
      simp only [heldOk, consumedOk, upOk, bind_ok, ite_eq_left past, ite_eq_right old, urgentNoted]
    | @signal held consumed up remaining out heldOk consumedOk upOk past fresh remainingOk refresh =>
      have news : ((¬ self.incarnation.recv_cold.urgent_signaled) ||
          (up > self.incarnation.recv.urgent)) = true := fresh
      simp only [heldOk, consumedOk, upOk, bind_ok, ite_eq_left past, ite_eq_left news, remainingOk]
      exact refresh

/-- The fields a run may change: the cold mask, the urgent pointer, what the
user has consumed, and the urgent report. Every other field stays. -/
theorem note_urgent_writes {self out : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (run : arrive.Conn.note_urgent iR iM eR eM self seg base = ok out) :
    ∃ (mask : U8) (pointer consumed remaining : U64) (signaled told pending : Bool),
      out = { self with
        incarnation := { self.incarnation with
          cold_mask := mask
          recv := { self.incarnation.recv with urgent := pointer }
          recv_cold := { self.incarnation.recv_cold with
            consumed := consumed, urgent_signaled := signaled } }
        reports := { self.reports with
          urgent := told, urgent_remaining := remaining, pending := pending } } := by
  cases (note_urgent_effect iR iM eR eM self seg base out).mp run with
  | within => exact ⟨_, _, _, _, _, _, _, rfl⟩
  | known => exact ⟨_, _, _, _, _, _, _, rfl⟩
  | @signal _ consumed up remaining _ _ _ _ _ _ _ refresh =>
    obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
      (urgentSignaled self up consumed remaining)
    rw [refreshed] at refresh
    cases Library.ok_inj refresh
    exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- `note_urgent` does not read the segment's flags. -/
theorem note_urgent_flags (self : conn.Conn B E) (seg : arrive.Seg) (flags : U8) (base : U64) :
    arrive.Conn.note_urgent iR iM eR eM self { seg with flags := flags } base =
      arrive.Conn.note_urgent iR iM eR eM self seg base := by
  unfold arrive.Conn.note_urgent
  rfl

end TcpEffect
