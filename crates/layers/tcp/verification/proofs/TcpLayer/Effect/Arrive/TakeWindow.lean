import FictionetLayerTcp.Groups.flight_Flight_has_retry
import Library
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Effect.Conn.TimersSettle
import FictionetLayerTcp.Groups.arrive_Conn_take_window
import FictionetLayerTcp.Groups.arrive_Conn_record_window

/-! # `Conn::take_window`, the one place proofs read it

`Conn::take_window self position una ack window` applies the segment's scaled
send window via `Conn::record_window` and keeps the result when `wl1`
and `wl2` already match `(position, ack)`. Otherwise `record_window` left
an older window in place, so `take_window` shrinks the prior send window
`self.incarnation.send.window` by `ack - una` using `seq::sub0`:

- When `wl1 = position` and `wl2 = ack` after `record_window`, returns
  the updated connection unchanged.
- Otherwise, when the shrunk window is `0`, writes `send.window := 0` and
  runs `alive.Conn.zwp_acked`.
- Otherwise, writes `send.window := shrunk` and returns the connection.

A window that is closed with nothing unacknowledged, where one of the two is new, restarts `una_since` and stops the
persist timer (`closedSince`),
and the row then goes through `Conn::start_wait` at its own time.

`take_window_effect` states a run as `TakeWindowRun`: the window part
(`WindowTakenRun`), then `closedSince` and `waitedRow`. This is the only file
that unfolds `arrive.Conn.take_window`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The connection `self` with `incarnation.send.window` set to `window`. -/
abbrev takeWindowWithWindow (self : conn.Conn B E) (window : U64) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        send := { self.incarnation.send with window := window } } }

/-- What `arrive.Conn.take_window` does to the window: the row it gives to
`start_wait`. -/
inductive WindowTakenRun (self : conn.Conn B E) (position una ack window : U64) :
    conn.Conn B E → Prop
  /-- `record_window` left `wl1 = position` and `wl2 = ack`: returns
  the updated connection directly. -/
  | matched {self1 : conn.Conn B E}
      (update_ok : arrive.Conn.record_window iR iM eR eM self position ack window = ok self1)
      (wl1_eq : self1.incarnation.send.wl1 = position)
      (wl2_eq : self1.incarnation.send.wl2 = ack) :
      WindowTakenRun self position una ack window self1
  /-- `wl1 ≠ position ∨ wl2 ≠ ack` and shrinking the prior send window by
  `ack - una` yields `0`: writes `send.window := 0` and runs `zwp_acked`. -/
  | shrunk_zero {self1 : conn.Conn B E} {diff : U64} {out : conn.Conn B E}
      (update_ok : arrive.Conn.record_window iR iM eR eM self position ack window = ok self1)
      (stale : self1.incarnation.send.wl1 ≠ position ∨ self1.incarnation.send.wl2 ≠ ack)
      (diff_ok : ack - una = ok diff)
      (sub0_ok : seq.sub0 self.incarnation.send.window diff = ok 0#u64)
      (zwp_ok : alive.Conn.zwp_acked iR iM eR eM (takeWindowWithWindow self1 0#u64) = ok out) :
      WindowTakenRun self position una ack window out
  /-- `wl1 ≠ position ∨ wl2 ≠ ack` and shrinking the prior send window by
  `ack - una` yields a nonzero `shrunk`: writes `send.window := shrunk`. -/
  | shrunk_nonzero {self1 : conn.Conn B E} {diff shrunk : U64}
      (update_ok : arrive.Conn.record_window iR iM eR eM self position ack window = ok self1)
      (stale : self1.incarnation.send.wl1 ≠ position ∨ self1.incarnation.send.wl2 ≠ ack)
      (diff_ok : ack - una = ok diff)
      (sub0_ok : seq.sub0 self.incarnation.send.window diff = ok shrunk)
      (nonzero : shrunk ≠ 0#u64) :
      WindowTakenRun self position una ack window (takeWindowWithWindow self1 shrunk)

/-- The window of `taken` is closed with nothing unacknowledged. One of the two is new: the window of `self` was open, or
the acknowledgment moved SND.UNA from `una` to `ack`. -/
abbrev WindowClosed (una ack : U64) (self taken : conn.Conn B E) : Prop :=
  (self.incarnation.send.window ≠ 0#u64 ∨ ack ≠ una) ∧ taken.incarnation.send.window = 0#u64 ∧
    taken.incarnation.send.max = taken.incarnation.send.una

/-- The row whose window was taken, with the time of a zero window: from here on (`WindowClosed`), `una_since` is the row's
time, and a persist timer set before stops. -/
def closedSince (una ack : U64) (self taken : conn.Conn B E) : conn.Conn B E :=
  { taken with
    incarnation :=
      { taken.incarnation with
        timers := if WindowClosed una ack self taken then persistAt taken.incarnation.timers seq.FAR
          else taken.incarnation.timers
        retrans :=
          { taken.incarnation.retrans with
            una_since := if WindowClosed una ack self taken then taken.now else taken.incarnation.retrans.una_since } } }

/-- A window that did not close leaves the row as it was. -/
theorem closedSince_of_not {una ack : U64} {self taken : conn.Conn B E} (still : ¬ WindowClosed una ack self taken) :
    closedSince una ack self taken = taken := by
  unfold closedSince
  rw [ite_eq_right still, ite_eq_right still]

theorem closedSince_open {una ack : U64} {self taken : conn.Conn B E}
    (open_ : taken.incarnation.send.window ≠ 0#u64) : closedSince una ack self taken = taken :=
  closedSince_of_not fun closed => open_ closed.2.1

/-- The last steps of the translated `take_window`: the time of a zero window, then `start_wait`. -/
private theorem closed_since_wait_eq (una ack : U64) (self taken : conn.Conn B E) :
    (do
      let (timers, retrans) ←
        if ((self.incarnation.send.window != 0#u64) || (ack != una)) && (taken.incarnation.send.window = 0#u64) &&
            (taken.incarnation.send.max = taken.incarnation.send.una) then do
          let timers ← conn.Timers.settle { taken.incarnation.timers with persist := seq.FAR }
          ok (timers, { taken.incarnation.retrans with una_since := taken.now })
        else ok (taken.incarnation.timers, taken.incarnation.retrans)
      output.Conn.start_wait iR iM eR eM
        { taken with incarnation := { taken.incarnation with timers := timers, retrans := retrans } }) =
      ok (waitedRow (closedSince una ack self taken)) := by
  rw [← start_wait_eq iR iM eR eM]
  unfold closedSince
  simp only [settle_eq, bind_ok, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc]
  split <;> (rw [bind_ok]; rfl)

/-- What a run of `arrive.Conn.take_window` produces. -/
inductive TakeWindowRun (self : conn.Conn B E) (position una ack window : U64) (out : conn.Conn B E) : Prop
  | mk {taken : conn.Conn B E}
      (window_ok : WindowTakenRun iR iM eR eM self position una ack window taken)
      (wait : out = waitedRow (closedSince una ack self taken)) :
      TakeWindowRun self position una ack window out

/-- Forward direction of `take_window_effect`. -/
theorem take_window_to_run {self out : conn.Conn B E} {position una ack window : U64}
    (h : arrive.Conn.take_window iR iM eR eM self position una ack window = ok out) :
    TakeWindowRun iR iM eR eM self position una ack window out := by
  unfold arrive.Conn.take_window at h
  obtain ⟨self1, hupd, h⟩ := Library.bind_ok_inv h
  obtain ⟨taken, htaken, wait⟩ := Library.bind_ok_inv h
  refine .mk ?_ (Library.ok_inj ((closed_since_wait_eq iR iM eR eM una ack self taken).symm.trans wait)).symm
  clear wait h
  by_cases hcond :
      ((self1.incarnation.send.wl1 != position) ||
        (self1.incarnation.send.wl2 != ack)) = true
  · rw [ite_eq_left hcond] at htaken
    have hstale :
        self1.incarnation.send.wl1 ≠ position ∨
          self1.incarnation.send.wl2 ≠ ack := by
      simp only [Bool.or_eq_true, bne_iff_ne] at hcond
      exact hcond
    obtain ⟨diff, hdiff, htaken⟩ := Library.bind_ok_inv htaken
    obtain ⟨shrunk, hsub0, htaken⟩ := Library.bind_ok_inv htaken
    by_cases hzero : shrunk = 0#u64
    · rw [ite_eq_left hzero] at htaken
      subst hzero
      exact .shrunk_zero hupd hstale hdiff hsub0 htaken
    · rw [ite_eq_right hzero] at htaken
      cases Library.ok_inj htaken
      exact .shrunk_nonzero hupd hstale hdiff hsub0 hzero
  · rw [ite_eq_right hcond] at htaken
    cases Library.ok_inj htaken
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hcond
    obtain ⟨hwl1, hwl2⟩ := hcond
    exact .matched hupd hwl1 hwl2

/-- Backward direction of `take_window_effect`. -/
theorem take_window_of_run {self out : conn.Conn B E} {position una ack window : U64}
    (run : TakeWindowRun iR iM eR eM self position una ack window out) :
    arrive.Conn.take_window iR iM eR eM self position una ack window = ok out := by
  obtain ⟨window_ok, wait⟩ := run
  have wait := (closed_since_wait_eq iR iM eR eM una ack self _).trans (congrArg ok wait.symm)
  unfold arrive.Conn.take_window
  match window_ok with
  | .matched (self1 := self1) (update_ok := hupd) (wl1_eq := hwl1) (wl2_eq := hwl2) =>
    have hcond :
        ((self1.incarnation.send.wl1 != position) ||
          (self1.incarnation.send.wl2 != ack)) = false := by
      simp only [hwl1, hwl2, bne_self_eq_false, Bool.false_or]
    simp only [hupd, bind_ok, hcond, Bool.false_eq_true, ↓reduceIte]
    exact wait
  | .shrunk_zero (self1 := self1) (update_ok := hupd) (stale := hstale)
      (diff_ok := hdiff) (sub0_ok := hsub0) (zwp_ok := hzwp) =>
    have hcond :
        ((self1.incarnation.send.wl1 != position) ||
          (self1.incarnation.send.wl2 != ack)) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne]
      exact hstale
    simp only [hupd, bind_ok, hcond, ↓reduceIte, hdiff, hsub0]
    rw [hzwp, bind_ok]
    exact wait
  | .shrunk_nonzero (self1 := self1) (update_ok := hupd) (stale := hstale)
      (diff_ok := hdiff) (sub0_ok := hsub0) (nonzero := hnonzero) =>
    have hcond :
        ((self1.incarnation.send.wl1 != position) ||
          (self1.incarnation.send.wl2 != ack)) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne]
      exact hstale
    simp only [hupd, bind_ok, hcond, ↓reduceIte, hdiff, hsub0]
    rw [ite_eq_right hnonzero, bind_ok]
    exact wait

/-- `arrive.Conn.take_window` succeeds with `out` iff `TakeWindowRun` holds. -/
theorem take_window_effect (self : conn.Conn B E) (position una ack window : U64)
    (out : conn.Conn B E) :
    arrive.Conn.take_window iR iM eR eM self position una ack window = ok out ↔
      TakeWindowRun iR iM eR eM self position una ack window out :=
  ⟨take_window_to_run iR iM eR eM, take_window_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.take_window` produces the same connection. -/
theorem TakeWindowRun.det {self : conn.Conn B E} {position una ack window : U64}
    {out1 out2 : conn.Conn B E}
    (h1 : TakeWindowRun iR iM eR eM self position una ack window out1)
    (h2 : TakeWindowRun iR iM eR eM self position una ack window out2) :
    out1 = out2 :=
  Library.ok_inj ((take_window_of_run iR iM eR eM h1).symm.trans
    (take_window_of_run iR iM eR eM h2))

end TcpEffect
