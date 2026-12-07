import FictionetLayerTcp.Groups.arrive_Conn_restore_time_wait
import TcpLayer.Effect.Alive.SettleIdle
import Library

/-! # `Conn::restore_time_wait`, the one place proofs read it

`Conn::restore_time_wait self` restores a saved `TIME-WAIT` incarnation when
`self.reopen.saved` is `some saved`:

- `no_saved`: `self.reopen.saved = none` -> returns `self` unchanged.
- `restored`: `self.reopen.saved = some saved` -> restores `saved` in
  `TimeWait` with `saved.timers.time_wait` and `wake`, preserves `COLD_DEFERRED`,
  `r1_advised`, and `negative_advice_owed` from `self`, sets `last_heard` and
  `keep_alive_from` to `self.now`, sets `keep_alive_at` and `user_timeout_at`
  to `FAR`, caps `challenge.count` at `self.settings.challenge_limit`, clears
  `reopen.saved`, `reopen.from_tw`, and all four buffers, settles `idle` from
  `self.settings`, refreshes the cold mask (`conn.Conn.refresh_cold_mask`), and
  marks `changed := true`.

`restore_time_wait_effect` states a run as `RestoreTimeWaitRun`. This is the
only file that unfolds `arrive.Conn.restore_time_wait`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row passed to `conn.Conn.refresh_cold_mask` when `restore_time_wait`
restores `saved`: `TimeWait` incarnation with `idle` settled from
`self.settings`, `COLD_DEFERRED` and R1 advice flags preserved from `self`,
`time_wait` and `wake` restored, `last_heard` and `keep_alive_from` at `now`,
`keep_alive_at` and `user_timeout_at` at `FAR`, `challenge.count` capped at
`challenge_limit`, `reopen.saved` and `reopen.from_tw` cleared, and all four
buffers cleared. -/
def restoreTimeWaitRow (self : conn.Conn B E) (saved : conn.Incarnation) : conn.Conn B E :=
  { self with
    incarnation :=
      { saved with
        state := conn.State.TimeWait,
        idle := TcpLayerSettleIdle.idleOf self.settings,
        cold_mask :=
          (saved.cold_mask &&& ~~~conn.COLD_DEFERRED) |||
            (self.incarnation.cold_mask &&& conn.COLD_DEFERRED),
        timers :=
          { conn.Timers.NONE with
            time_wait := saved.timers.time_wait,
            wake := saved.timers.time_wait },
        last_heard := self.now,
        keep_alive_from := self.now,
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        retrans :=
          { saved.retrans with
            r1_advised := self.incarnation.retrans.r1_advised,
            negative_advice_owed := self.incarnation.retrans.negative_advice_owed },
        challenge :=
          { saved.challenge with
            count :=
              if saved.challenge.count > self.settings.challenge_limit
              then self.settings.challenge_limit
              else saved.challenge.count } },
    reopen := { self.reopen with saved := none, from_tw := false },
    sacked := { self.sacked with len := 0#usize, dropped := 0#u64 },
    send_buffer := { self.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { self.recv_buffer with start := 0#usize, len := 0#usize },
    early := { self.early with len := 0#usize, dropped := 0#u64 } }

/-- What a run of `arrive.Conn.restore_time_wait` produces. -/
inductive RestoreTimeWaitRun (self : conn.Conn B E) : conn.Conn B E → Prop
  /-- No saved incarnation: returns `self` unchanged. -/
  | no_saved
      (no_saved : self.reopen.saved = none) :
      RestoreTimeWaitRun self self
  /-- Saved incarnation present: restores `TIME-WAIT`, refreshes the cold mask,
  and marks `changed`. -/
  | restored {saved : conn.Incarnation} {refreshed : conn.Conn B E}
      (has_saved : self.reopen.saved = some saved)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (restoreTimeWaitRow self saved) = ok refreshed) :
      RestoreTimeWaitRun self { refreshed with changed := true }

/-- Every run of `arrive.Conn.restore_time_wait` produces the same connection. -/
theorem RestoreTimeWaitRun.det {self out1 out2 : conn.Conn B E}
    (h1 : RestoreTimeWaitRun iR iM eR eM self out1)
    (h2 : RestoreTimeWaitRun iR iM eR eM self out2) :
    out1 = out2 := by
  match h1 with
  | .no_saved (no_saved := hnone1) =>
    match h2 with
    | .no_saved .. => rfl
    | .restored (has_saved := hsome2) .. =>
      cases hnone1.symm.trans hsome2
  | .restored (saved := s1) (has_saved := hsome1) (refresh_ok := href1) =>
    match h2 with
    | .no_saved (no_saved := hnone2) =>
      cases hnone2.symm.trans hsome1
    | .restored (saved := s2) (has_saved := hsome2) (refresh_ok := href2) =>
      cases Option.some.inj (hsome1.symm.trans hsome2)
      cases Library.ok_inj (href1.symm.trans href2)
      rfl

private theorem if_ok_eq {α : Type _} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b) = ok (if c then a else b) := by
  split <;> rfl

private theorem restore_time_wait_some_eq (self : conn.Conn B E) (saved : conn.Incarnation)
    (hsaved : self.reopen.saved = some saved) :
    arrive.Conn.restore_time_wait iR iM eR eM self =
      (do
        let refreshed ← conn.Conn.refresh_cold_mask iR iM eR eM (restoreTimeWaitRow self saved)
        ok { refreshed with changed := true }) := by
  unfold arrive.Conn.restore_time_wait
  rw [hsaved]
  dsimp only
  unfold ring.Ring.clear assemble.Runs.clear
  simp only [lift, bind_ok, if_ok_eq, TcpLayerSettleIdle.settle_idle_eq]
  unfold restoreTimeWaitRow
  rfl

/-- Reading a run of `arrive.Conn.restore_time_wait`. -/
theorem restore_time_wait_to_run {self out : conn.Conn B E}
    (h : arrive.Conn.restore_time_wait iR iM eR eM self = ok out) :
    RestoreTimeWaitRun iR iM eR eM self out := by
  cases hsaved : self.reopen.saved with
  | none =>
    unfold arrive.Conn.restore_time_wait at h
    rw [hsaved] at h
    dsimp only at h
    cases Library.ok_inj h
    exact .no_saved hsaved
  | some saved =>
    rw [restore_time_wait_some_eq iR iM eR eM self saved hsaved] at h
    obtain ⟨refreshed, href, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    exact .restored hsaved href

/-- Building a run of `arrive.Conn.restore_time_wait`. -/
theorem restore_time_wait_of_run {self out : conn.Conn B E}
    (run : RestoreTimeWaitRun iR iM eR eM self out) :
    arrive.Conn.restore_time_wait iR iM eR eM self = ok out := by
  match run with
  | .no_saved (no_saved := hsaved) =>
    unfold arrive.Conn.restore_time_wait
    rw [hsaved]
  | .restored (saved := saved) (has_saved := hsaved) (refresh_ok := href) =>
    rw [restore_time_wait_some_eq iR iM eR eM self saved hsaved, href, bind_ok]

/-- The effect lemma of `Conn::restore_time_wait`. -/
theorem restore_time_wait_effect (self out : conn.Conn B E) :
    arrive.Conn.restore_time_wait iR iM eR eM self = ok out ↔
      RestoreTimeWaitRun iR iM eR eM self out :=
  ⟨restore_time_wait_to_run iR iM eR eM, restore_time_wait_of_run iR iM eR eM⟩

/-- With no saved incarnation, `Conn::restore_time_wait` leaves `self` unchanged. -/
theorem restore_time_wait_none_eq {self : conn.Conn B E}
    (no_saved : self.reopen.saved = none) :
    arrive.Conn.restore_time_wait iR iM eR eM self = ok self :=
  restore_time_wait_of_run iR iM eR eM (.no_saved no_saved)

end TcpEffect
