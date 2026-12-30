import FictionetLayerTcp.Groups.output_Conn_restart_after_idle
import Library
import TcpLayer.Effect.Congestion.CubicIdleRestart
import TcpLayer.Effect.Congestion.IdleRestart
import TcpLayer.Effect.Seq.Min64

/-! # `Conn::restart_after_idle`, the one place proofs read it

`restart_after_idle` leaves a row alone whose text the layer below put off. It measures idle time `seq.sub0 now last_send` and `rto_ms`,
unless the window is already at or below the initial window. It
then dispatches to `congestion.idle_restart` (Reno) or
`congestion.cubic_idle_restart` (Cubic), returning whether `cwnd` shrank along
with the updated row.

`restart_after_idle_effect` states the unchanged case and both algorithm arms as `RestartAfterIdleRun`.
This is the only file that unfolds `output.Conn.restart_after_idle`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `restart_after_idle` answers. -/
inductive RestartAfterIdleRun (self : conn.Conn B E) (now : U64) : Bool × conn.Conn B E → Prop
  | put_off (deferred : self.incarnation.retrans.first_handoff = .Deferred) :
      RestartAfterIdleRun self now (false, self)
  | unchanged {initial : U64}
      (first : self.incarnation.retrans.first_handoff = .None)
      (initial_ok : congestion.initial_window self.incarnation.congestion.mss = ok initial)
      (small : self.incarnation.congestion.cwnd ≤ initial) :
      RestartAfterIdleRun self now (false, self)
  | reno {initial idle rto : U64} {c : congestion.Congestion}
      (first : self.incarnation.retrans.first_handoff = .None)
      (initial_ok : congestion.initial_window self.incarnation.congestion.mss = ok initial)
      (large : ¬ self.incarnation.congestion.cwnd ≤ initial)
      (idle_ok : seq.sub0 now self.incarnation.last_send = ok idle)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM self = ok rto)
      (alg : self.settings.algorithm = .Reno)
      (restart_ok : congestion.idle_restart self.incarnation.congestion idle rto = ok c) :
      RestartAfterIdleRun self now
        (decide (c.cwnd < self.incarnation.congestion.cwnd),
          { self with incarnation := { self.incarnation with congestion := c } })
  | cubic {initial idle rto : U64} {c : congestion.Congestion} {cb : congestion.Cubic}
      (first : self.incarnation.retrans.first_handoff = .None)
      (initial_ok : congestion.initial_window self.incarnation.congestion.mss = ok initial)
      (large : ¬ self.incarnation.congestion.cwnd ≤ initial)
      (idle_ok : seq.sub0 now self.incarnation.last_send = ok idle)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM self = ok rto)
      (alg : self.settings.algorithm = .Cubic)
      (restart_ok : congestion.cubic_idle_restart self.incarnation.congestion
        self.incarnation.cc.cubic idle rto = ok (c, cb)) :
      RestartAfterIdleRun self now
        (decide (c.cwnd < self.incarnation.congestion.cwnd),
          { self with incarnation := { self.incarnation with
            congestion := c, cc := { cubic := cb } } })

/-- `restart_after_idle` leaves a row alone whose text was put off. -/
private theorem restart_after_idle_eq (self : conn.Conn B E) (now : U64) :
    output.Conn.restart_after_idle iR iM eR eM self now =
      (match self.incarnation.retrans.first_handoff with
      | .Deferred => ok (false, self)
      | .None => do
        let i ← congestion.initial_window self.incarnation.congestion.mss
        if self.incarnation.congestion.cwnd <= i then ok (false, self)
        else
          let idle ← seq.sub0 now self.incarnation.last_send
          let rto ← conn.Conn.rto_ms iR iM eR eM self
          let (c, c1) ←
            match self.settings.algorithm with
            | .Reno => do
              let c2 ← congestion.idle_restart self.incarnation.congestion idle rto
              ok (c2, self.incarnation.cc)
            | .Cubic => do
              let (c2, cb) ←
                congestion.cubic_idle_restart self.incarnation.congestion self.incarnation.cc.cubic idle rto
              ok (c2, ({ cubic := cb } : conn.Cc))
          ok (c.cwnd < self.incarnation.congestion.cwnd,
            { self with incarnation := { self.incarnation with congestion := c, cc := c1 } }) : Result _) := by
  unfold output.Conn.restart_after_idle
  cases first : self.incarnation.retrans.first_handoff <;>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] <;> rw [← first]
  rfl

theorem restart_after_idle_to_run {self : conn.Conn B E} {now : U64} {res : Bool × conn.Conn B E}
    (h : output.Conn.restart_after_idle iR iM eR eM self now = ok res) :
    RestartAfterIdleRun iR iM eR eM self now res := by
  rw [restart_after_idle_eq] at h
  split at h
  next deferred => exact Library.ok_inj h ▸ .put_off deferred
  next first =>
  obtain ⟨initial, hinitial, rest⟩ := Library.bind_ok_inv h
  split at rest
  next small =>
    cases Library.ok_inj rest
    exact .unchanged first hinitial small
  next small =>
    obtain ⟨idle, hidle, h1⟩ := Library.bind_ok_inv rest
    obtain ⟨rto, hrto, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨c, c1⟩, hmatch, h3⟩ := Library.bind_ok_inv h2
    simp only [uncurry_apply_pair] at h3
    have hret := Library.ok_inj h3
    subst hret
    cases halg : self.settings.algorithm with
    | Reno =>
      rw [halg] at hmatch
      obtain ⟨c2, hc, h4⟩ := Library.bind_ok_inv hmatch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h4)
      exact .reno first hinitial small hidle hrto halg hc
    | Cubic =>
      rw [halg] at hmatch
      obtain ⟨⟨c2, cb⟩, hcb, h4⟩ := Library.bind_ok_inv hmatch
      simp only [uncurry_apply_pair] at h4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h4)
      exact .cubic first hinitial small hidle hrto halg hcb

theorem restart_after_idle_of_run {self : conn.Conn B E} {now : U64} {res : Bool × conn.Conn B E}
    (run : RestartAfterIdleRun iR iM eR eM self now res) :
    output.Conn.restart_after_idle iR iM eR eM self now = ok res := by
  rw [restart_after_idle_eq]
  match run with
  | .put_off deferred => simp only [deferred]
  | .unchanged first hinitial small =>
    simp only [first, hinitial, bind_ok, ite_eq_left small]
  | .reno (first := first) (initial_ok := hinitial) (large := large) (idle_ok := hidle) (rto_ok := hrto) (alg := halg) (restart_ok := hc) =>
    simp only [hinitial, bind_ok, ite_eq_right large, first, hidle, hrto, halg, hc, uncurry_apply_pair]
  | .cubic (first := first) (initial_ok := hinitial) (large := large) (idle_ok := hidle) (rto_ok := hrto) (alg := halg) (restart_ok := hcb) =>
    simp only [hinitial, bind_ok, ite_eq_right large, first, hidle, hrto, halg, hcb, uncurry_apply_pair]

/-- `RestartAfterIdleRun` is deterministic. -/
theorem RestartAfterIdleRun.det {self : conn.Conn B E} {now : U64} {r1 r2 : Bool × conn.Conn B E}
    (h1 : RestartAfterIdleRun iR iM eR eM self now r1)
    (h2 : RestartAfterIdleRun iR iM eR eM self now r2) : r1 = r2 :=
  Library.ok_inj ((restart_after_idle_of_run iR iM eR eM h1).symm.trans
    (restart_after_idle_of_run iR iM eR eM h2))

/-- The effect lemma of `restart_after_idle`, the only proof that unfolds it. -/
theorem restart_after_idle_effect (self : conn.Conn B E) (now : U64) (res : Bool × conn.Conn B E) :
    output.Conn.restart_after_idle iR iM eR eM self now = ok res ↔
      RestartAfterIdleRun iR iM eR eM self now res :=
  ⟨restart_after_idle_to_run iR iM eR eM, restart_after_idle_of_run iR iM eR eM⟩

/-- The fields and flag returned by `restart_after_idle`. -/
inductive RestartAfterIdleShape (self : conn.Conn B E) (reduced : Bool) (out : conn.Conn B E) : Prop
  | changed (congestion : congestion.Congestion) (controller : conn.Cc)
      (reduced_eq : reduced = decide (congestion.cwnd < self.incarnation.congestion.cwnd))
      (row_eq : out = { self with incarnation := { self.incarnation with
        congestion := congestion, cc := controller } }) :
      RestartAfterIdleShape self reduced out

/-- Read the returned fields without choosing a congestion algorithm. -/
theorem restart_after_idle_shape {self : conn.Conn B E} {now : U64}
    {reduced : Bool} {out : conn.Conn B E}
    (h : output.Conn.restart_after_idle iR iM eR eM self now = ok (reduced, out)) :
    RestartAfterIdleShape self reduced out := by
  match (restart_after_idle_effect iR iM eR eM self now (reduced, out)).mp h with
  | .put_off _ | .unchanged .. => exact ⟨_, _, by simp, rfl⟩
  | .reno .. => exact ⟨_, _, rfl, rfl⟩
  | .cubic .. => exact ⟨_, _, rfl, rfl⟩

/-- A window that is no smaller than it was is the same. -/
theorem restart_after_idle_kept {self out : conn.Conn B E} {now : U64}
    (run : output.Conn.restart_after_idle iR iM eR eM self now = ok (false, out)) :
    ∃ cc, out = { self with incarnation.cc := cc } := by
  have same {mss cwnd : U64} (clamped : seq.min64 mss self.incarnation.congestion.cwnd = ok cwnd)
      (kept : false = decide (cwnd < self.incarnation.congestion.cwnd)) : cwnd = self.incarnation.congestion.cwnd :=
    UScalar.eq_of_val_eq (Nat.le_antisymm ((min64_val clamped).trans_le (Nat.min_le_right ..))
      (Nat.le_of_not_lt (of_decide_eq_false kept.symm)))
  generalize is : (false, out) = res at run
  cases (restart_after_idle_effect iR iM eR eM self now res).mp run with
  | put_off | unchanged => cases is; exact ⟨_, rfl⟩
  | reno _ _ _ _ _ _ restart =>
    obtain ⟨kept, rfl⟩ := Prod.mk.inj is
    cases (Congestion.idle_restart_effect ..).mp restart with
    | restarted _ _ clamped => cases same clamped kept; exact ⟨_, rfl⟩
    | kept => exact ⟨_, rfl⟩
  | cubic _ _ _ _ _ _ restart =>
    obtain ⟨kept, rfl⟩ := Prod.mk.inj is
    cases (Congestion.cubic_idle_restart_effect ..).mp restart with
    | restarted _ _ clamped => cases same clamped kept; exact ⟨_, rfl⟩
    | kept => exact ⟨_, rfl⟩

end TcpEffect
