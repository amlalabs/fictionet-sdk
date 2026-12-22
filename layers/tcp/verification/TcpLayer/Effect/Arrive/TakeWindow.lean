import FictionetLayerTcp.Groups.flight_Flight_has_retry
import Library
import FictionetLayerTcp.Groups.arrive_Conn_take_window
import FictionetLayerTcp.Groups.arrive_Conn_update_window_scaled

/-! # `Conn::take_window`, the one place proofs read it

`Conn::take_window self position una ack window` applies the segment's scaled
send window via `Conn::update_window_scaled` and keeps the result when `wl1`
and `wl2` already match `(position, ack)`. Otherwise `update_window_scaled` left
an older window in place, so `take_window` shrinks the prior send window
`self.incarnation.send.window` by `ack - una` using `seq::sub0`:

- When `wl1 = position` and `wl2 = ack` after `update_window_scaled`, returns
  the updated connection unchanged.
- Otherwise, when the shrunk window is `0`, writes `send.window := 0` and
  runs `alive.Conn.zwp_acked`.
- Otherwise, writes `send.window := shrunk` and returns the connection.

`take_window_effect` states a run as `TakeWindowRun`. This is the only file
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

/-- What a run of `arrive.Conn.take_window` produces. -/
inductive TakeWindowRun (self : conn.Conn B E) (position una ack window : U64) :
    conn.Conn B E → Prop
  /-- `update_window_scaled` left `wl1 = position` and `wl2 = ack`: returns
  the updated connection directly. -/
  | matched {self1 : conn.Conn B E}
      (update_ok : arrive.Conn.update_window_scaled iR iM eR eM self position ack window = ok self1)
      (wl1_eq : self1.incarnation.send.wl1 = position)
      (wl2_eq : self1.incarnation.send.wl2 = ack) :
      TakeWindowRun self position una ack window self1
  /-- `wl1 ≠ position ∨ wl2 ≠ ack` and shrinking the prior send window by
  `ack - una` yields `0`: writes `send.window := 0` and runs `zwp_acked`. -/
  | shrunk_zero {self1 : conn.Conn B E} {diff : U64} {out : conn.Conn B E}
      (update_ok : arrive.Conn.update_window_scaled iR iM eR eM self position ack window = ok self1)
      (stale : self1.incarnation.send.wl1 ≠ position ∨ self1.incarnation.send.wl2 ≠ ack)
      (diff_ok : ack - una = ok diff)
      (sub0_ok : seq.sub0 self.incarnation.send.window diff = ok 0#u64)
      (zwp_ok : alive.Conn.zwp_acked iR iM eR eM (takeWindowWithWindow self1 0#u64) = ok out) :
      TakeWindowRun self position una ack window out
  /-- `wl1 ≠ position ∨ wl2 ≠ ack` and shrinking the prior send window by
  `ack - una` yields a nonzero `shrunk`: writes `send.window := shrunk`. -/
  | shrunk_nonzero {self1 : conn.Conn B E} {diff shrunk : U64}
      (update_ok : arrive.Conn.update_window_scaled iR iM eR eM self position ack window = ok self1)
      (stale : self1.incarnation.send.wl1 ≠ position ∨ self1.incarnation.send.wl2 ≠ ack)
      (diff_ok : ack - una = ok diff)
      (sub0_ok : seq.sub0 self.incarnation.send.window diff = ok shrunk)
      (nonzero : shrunk ≠ 0#u64) :
      TakeWindowRun self position una ack window (takeWindowWithWindow self1 shrunk)

/-- Forward direction of `take_window_effect`. -/
theorem take_window_to_run {self out : conn.Conn B E} {position una ack window : U64}
    (h : arrive.Conn.take_window iR iM eR eM self position una ack window = ok out) :
    TakeWindowRun iR iM eR eM self position una ack window out := by
  unfold arrive.Conn.take_window at h
  obtain ⟨self1, hupd, h⟩ := Library.bind_ok_inv h
  by_cases hcond :
      ((self1.incarnation.send.wl1 != position) ||
        (self1.incarnation.send.wl2 != ack)) = true
  · rw [ite_eq_left hcond] at h
    have hstale :
        self1.incarnation.send.wl1 ≠ position ∨
          self1.incarnation.send.wl2 ≠ ack := by
      simp only [Bool.or_eq_true, bne_iff_ne] at hcond
      exact hcond
    obtain ⟨diff, hdiff, h⟩ := Library.bind_ok_inv h
    obtain ⟨shrunk, hsub0, h⟩ := Library.bind_ok_inv h
    by_cases hzero : shrunk = 0#u64
    · rw [ite_eq_left hzero] at h
      subst hzero
      exact .shrunk_zero hupd hstale hdiff hsub0 h
    · rw [ite_eq_right hzero] at h
      cases Library.ok_inj h
      exact .shrunk_nonzero hupd hstale hdiff hsub0 hzero
  · rw [ite_eq_right hcond] at h
    cases Library.ok_inj h
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hcond
    obtain ⟨hwl1, hwl2⟩ := hcond
    exact .matched hupd hwl1 hwl2

/-- Backward direction of `take_window_effect`. -/
theorem take_window_of_run {self out : conn.Conn B E} {position una ack window : U64}
    (run : TakeWindowRun iR iM eR eM self position una ack window out) :
    arrive.Conn.take_window iR iM eR eM self position una ack window = ok out := by
  unfold arrive.Conn.take_window
  match run with
  | .matched (self1 := self1) (update_ok := hupd) (wl1_eq := hwl1) (wl2_eq := hwl2) =>
    have hcond :
        ((self1.incarnation.send.wl1 != position) ||
          (self1.incarnation.send.wl2 != ack)) = false := by
      simp only [hwl1, hwl2, bne_self_eq_false, Bool.false_or]
    simp only [hupd, bind_ok, hcond, Bool.false_eq_true, ↓reduceIte]
  | .shrunk_zero (self1 := self1) (update_ok := hupd) (stale := hstale)
      (diff_ok := hdiff) (sub0_ok := hsub0) (zwp_ok := hzwp) =>
    have hcond :
        ((self1.incarnation.send.wl1 != position) ||
          (self1.incarnation.send.wl2 != ack)) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne]
      exact hstale
    simp only [hupd, bind_ok, hcond, ↓reduceIte, hdiff, hsub0]
    exact hzwp
  | .shrunk_nonzero (self1 := self1) (update_ok := hupd) (stale := hstale)
      (diff_ok := hdiff) (sub0_ok := hsub0) (nonzero := hnonzero) =>
    have hcond :
        ((self1.incarnation.send.wl1 != position) ||
          (self1.incarnation.send.wl2 != ack)) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne]
      exact hstale
    simp only [hupd, bind_ok, hcond, ↓reduceIte, hdiff, hsub0]
    rw [ite_eq_right hnonzero]

/-- `arrive.Conn.take_window` succeeds with `out` iff `TakeWindowRun` holds. -/
theorem take_window_effect (self : conn.Conn B E) (position una ack window : U64)
    (out : conn.Conn B E) :
    arrive.Conn.take_window iR iM eR eM self position una ack window = ok out ↔
      TakeWindowRun iR iM eR eM self position una ack window out :=
  ⟨take_window_to_run iR iM eR eM, take_window_of_run iR iM eR eM⟩

/-- When `wl1 ≠ position ∨ wl2 ≠ ack` and shrinking the prior send window by
`ack - una` yields `0`, `arrive.Conn.take_window` delegates to
`alive.Conn.zwp_acked`. -/
theorem take_window_shrunk_zero_eq {self self1 : conn.Conn B E}
    {position una ack window diff : U64}
    (update_ok : arrive.Conn.update_window_scaled iR iM eR eM self position ack window = ok self1)
    (stale : self1.incarnation.send.wl1 ≠ position ∨ self1.incarnation.send.wl2 ≠ ack)
    (diff_ok : ack - una = ok diff)
    (sub0_ok : seq.sub0 self.incarnation.send.window diff = ok 0#u64) :
    arrive.Conn.take_window iR iM eR eM self position una ack window =
      alive.Conn.zwp_acked iR iM eR eM (takeWindowWithWindow self1 0#u64) := by
  have hcond : ((self1.incarnation.send.wl1 != position) ||
      (self1.incarnation.send.wl2 != ack)) = true := by
    simp only [Bool.or_eq_true, bne_iff_ne]
    exact stale
  unfold arrive.Conn.take_window
  simp only [update_ok, bind_ok, hcond, ↓reduceIte, diff_ok, sub0_ok]

/-- Every run of `arrive.Conn.take_window` produces the same connection. -/
theorem TakeWindowRun.det {self : conn.Conn B E} {position una ack window : U64}
    {out1 out2 : conn.Conn B E}
    (h1 : TakeWindowRun iR iM eR eM self position una ack window out1)
    (h2 : TakeWindowRun iR iM eR eM self position una ack window out2) :
    out1 = out2 :=
  Library.ok_inj ((take_window_of_run iR iM eR eM h1).symm.trans
    (take_window_of_run iR iM eR eM h2))

end TcpEffect
