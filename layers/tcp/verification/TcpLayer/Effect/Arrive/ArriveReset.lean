import FictionetLayerTcp.Groups.conn_Conn_owe_challenge_ack
import Library
import FictionetLayerTcp.Groups.arrive_Conn_arrive_reset

/-! # `Conn::arrive_reset`, the one place proofs read it

`Conn::arrive_reset self sequence` handles the second check for an incoming RST
segment (RFC 5961 sections 3.2 and 7, RFC 9293 section 3.4):

- `reset`: `lift_seq recv.next sequence = recv.next` -> resets the connection
  (`arrive.Conn.reset`).
- `challenge_not_owed`: `lift_seq recv.next sequence` is strictly inside
  `(RCV.NXT, RCV.NXT + RCV.WND)` (`seq.in_window`), and `owe_challenge_ack`
  leaves `ack_owed = false` -> returns `self1`.
- `challenge_owed`: `lift_seq recv.next sequence` is strictly inside
  `(RCV.NXT, RCV.NXT + RCV.WND)`, and `owe_challenge_ack` leaves
  `ack_owed = true` -> sets `owes := true`.
- `out_of_window`: `lift_seq recv.next sequence` is not `recv.next` and falls
  outside `(RCV.NXT, RCV.NXT + RCV.WND)` -> drops silently, leaving `self`
  unchanged.

`arrive_reset_effect` states a run as `ArriveResetRun`. This is the only file
that unfolds `arrive.Conn.arrive_reset`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.arrive_reset` produces. -/
inductive ArriveResetRun (self : conn.Conn B E) (sequence : U32) : conn.Conn B E → Prop
  /-- Lifted sequence number equals `RCV.NXT`: resets the connection. -/
  | reset {out : conn.Conn B E}
      (lift_ok : seq.lift_seq self.incarnation.recv.next sequence = ok self.incarnation.recv.next)
      (reset_ok : arrive.Conn.reset iR iM eR eM self = ok out) :
      ArriveResetRun self sequence out
  /-- Lifted sequence number is strictly in the receive window and
  `owe_challenge_ack` leaves `ack_owed` false: returns `self1` without setting
  `owes`. -/
  | challenge_not_owed {position window : U64} {self1 : conn.Conn B E}
      (lift_ok : seq.lift_seq self.incarnation.recv.next sequence = ok position)
      (not_next : position ≠ self.incarnation.recv.next)
      (window_ok : conn.Conn.receive_window iR iM eR eM self = ok window)
      (in_win : seq.in_window self.incarnation.recv.next window position = ok true)
      (owe_ok : conn.Conn.owe_challenge_ack iR iM eR eM self = ok self1)
      (not_owed : self1.incarnation.ack_owed = false) :
      ArriveResetRun self sequence self1
  /-- Lifted sequence number is strictly in the receive window and
  `owe_challenge_ack` leaves `ack_owed` true: sets `owes := true`. -/
  | challenge_owed {position window : U64} {self1 : conn.Conn B E}
      (lift_ok : seq.lift_seq self.incarnation.recv.next sequence = ok position)
      (not_next : position ≠ self.incarnation.recv.next)
      (window_ok : conn.Conn.receive_window iR iM eR eM self = ok window)
      (in_win : seq.in_window self.incarnation.recv.next window position = ok true)
      (owe_ok : conn.Conn.owe_challenge_ack iR iM eR eM self = ok self1)
      (owed : self1.incarnation.ack_owed = true) :
      ArriveResetRun self sequence { self1 with owes := true }
  /-- Lifted sequence number is outside the receive window: drops silently,
  leaving `self` unchanged. -/
  | out_of_window {position window : U64}
      (lift_ok : seq.lift_seq self.incarnation.recv.next sequence = ok position)
      (not_next : position ≠ self.incarnation.recv.next)
      (window_ok : conn.Conn.receive_window iR iM eR eM self = ok window)
      (not_in_win : seq.in_window self.incarnation.recv.next window position = ok false) :
      ArriveResetRun self sequence self

theorem arrive_reset_to_run {self out : conn.Conn B E} {sequence : U32}
    (h : arrive.Conn.arrive_reset iR iM eR eM self sequence = ok out) :
    ArriveResetRun iR iM eR eM self sequence out := by
  unfold arrive.Conn.arrive_reset at h
  obtain ⟨position, hpos, h⟩ := Library.bind_ok_inv h
  by_cases hnext : position = self.incarnation.recv.next
  · simp only [hnext, ↓reduceIte] at h
    subst hnext
    exact .reset hpos h
  · simp only [hnext, ↓reduceIte] at h
    obtain ⟨window, hwin, h⟩ := Library.bind_ok_inv h
    obtain ⟨inWin, hin, h⟩ := Library.bind_ok_inv h
    cases inWin
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .out_of_window hpos hnext hwin hin
    · simp only [↓reduceIte] at h
      obtain ⟨self1, howe, h⟩ := Library.bind_ok_inv h
      cases howed : self1.incarnation.ack_owed
      · simp only [howed, Bool.false_eq_true, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .challenge_not_owed hpos hnext hwin hin howe howed
      · simp only [howed, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .challenge_owed hpos hnext hwin hin howe howed

theorem arrive_reset_of_run {self out : conn.Conn B E} {sequence : U32}
    (run : ArriveResetRun iR iM eR eM self sequence out) :
    arrive.Conn.arrive_reset iR iM eR eM self sequence = ok out := by
  unfold arrive.Conn.arrive_reset
  cases run with
  | reset lift_ok reset_ok =>
    simp only [lift_ok, bind_ok, ↓reduceIte]
    exact reset_ok
  | challenge_not_owed lift_ok not_next window_ok in_win owe_ok not_owed =>
    simp only [lift_ok, bind_ok, not_next, ↓reduceIte]
    simp only [window_ok, bind_ok, in_win, ↓reduceIte, owe_ok, not_owed, Bool.false_eq_true]
  | challenge_owed lift_ok not_next window_ok in_win owe_ok owed =>
    simp only [lift_ok, bind_ok, not_next, ↓reduceIte]
    simp only [window_ok, bind_ok, in_win, ↓reduceIte, owe_ok, owed]
  | out_of_window lift_ok not_next window_ok not_in_win =>
    simp only [lift_ok, bind_ok, not_next, ↓reduceIte]
    simp only [window_ok, bind_ok, not_in_win, Bool.false_eq_true, ↓reduceIte]

/-- `arrive.Conn.arrive_reset` succeeds with `out` iff `ArriveResetRun` holds. -/
theorem arrive_reset_effect (self : conn.Conn B E) (sequence : U32) (out : conn.Conn B E) :
    arrive.Conn.arrive_reset iR iM eR eM self sequence = ok out ↔
      ArriveResetRun iR iM eR eM self sequence out :=
  ⟨arrive_reset_to_run iR iM eR eM, arrive_reset_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.arrive_reset` produces the same connection. -/
theorem ArriveResetRun.det {self out1 out2 : conn.Conn B E} {sequence : U32}
    (h1 : ArriveResetRun iR iM eR eM self sequence out1)
    (h2 : ArriveResetRun iR iM eR eM self sequence out2) : out1 = out2 :=
  Library.ok_inj ((arrive_reset_of_run iR iM eR eM h1).symm.trans
    (arrive_reset_of_run iR iM eR eM h2))

/-- When the lifted sequence number equals `RCV.NXT`, `arrive.Conn.arrive_reset`
resets the connection. -/
theorem arrive_reset_at_next_eq {self out : conn.Conn B E} {sequence : U32}
    (lift_ok : seq.lift_seq self.incarnation.recv.next sequence = ok self.incarnation.recv.next)
    (reset_ok : arrive.Conn.reset iR iM eR eM self = ok out) :
    arrive.Conn.arrive_reset iR iM eR eM self sequence = ok out :=
  (arrive_reset_effect iR iM eR eM self sequence out).mpr (.reset lift_ok reset_ok)

/-- When the lifted sequence number is not `RCV.NXT` and falls outside the
receive window, `arrive.Conn.arrive_reset` leaves `self` unchanged. -/
theorem arrive_reset_out_of_window_eq {self : conn.Conn B E} {sequence : U32}
    {position window : U64}
    (lift_ok : seq.lift_seq self.incarnation.recv.next sequence = ok position)
    (not_next : position ≠ self.incarnation.recv.next)
    (window_ok : conn.Conn.receive_window iR iM eR eM self = ok window)
    (not_in_win : seq.in_window self.incarnation.recv.next window position = ok false) :
    arrive.Conn.arrive_reset iR iM eR eM self sequence = ok self :=
  (arrive_reset_effect iR iM eR eM self sequence self).mpr
    (.out_of_window lift_ok not_next window_ok not_in_win)

end TcpEffect
