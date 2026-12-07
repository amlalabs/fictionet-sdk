import FictionetLayerTcp.Groups.output_Conn_restart_after_idle
import Library

/-! # `Conn::restart_after_idle`, the one place proofs read it

`restart_after_idle` measures idle time `seq.sub0 now last_send` and `rto_ms`,
then dispatches to `congestion.idle_restart` (Reno) or
`congestion.cubic_idle_restart` (Cubic), returning whether `cwnd` shrank along
with the updated row.

`restart_after_idle_effect` states both algorithm arms as `RestartAfterIdleRun`.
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
  | reno {idle rto : U64} {c : congestion.Congestion}
      (idle_ok : seq.sub0 now self.incarnation.last_send = ok idle)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM self = ok rto)
      (alg : self.settings.algorithm = .Reno)
      (restart_ok : congestion.idle_restart self.incarnation.congestion idle rto = ok c) :
      RestartAfterIdleRun self now
        (decide (c.cwnd < self.incarnation.congestion.cwnd),
          { self with incarnation := { self.incarnation with congestion := c } })
  | cubic {idle rto : U64} {c : congestion.Congestion} {cb : congestion.Cubic}
      (idle_ok : seq.sub0 now self.incarnation.last_send = ok idle)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM self = ok rto)
      (alg : self.settings.algorithm = .Cubic)
      (restart_ok : congestion.cubic_idle_restart self.incarnation.congestion
        self.incarnation.cc.cubic idle rto = ok (c, cb)) :
      RestartAfterIdleRun self now
        (decide (c.cwnd < self.incarnation.congestion.cwnd),
          { self with incarnation := { self.incarnation with
            congestion := c, cc := { cubic := cb } } })

/-- `RestartAfterIdleRun` is deterministic. -/
theorem RestartAfterIdleRun.det {self : conn.Conn B E} {now : U64} {r1 r2 : Bool × conn.Conn B E}
    (h1 : RestartAfterIdleRun iR iM eR eM self now r1)
    (h2 : RestartAfterIdleRun iR iM eR eM self now r2) : r1 = r2 := by
  match h1, h2 with
  | .reno (idle_ok := hi1) (rto_ok := hr1) (restart_ok := hs1) ..,
    .reno (idle_ok := hi2) (rto_ok := hr2) (restart_ok := hs2) .. =>
    rw [hi1, Result.ok.injEq] at hi2; subst hi2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hs1, Result.ok.injEq] at hs2; subst hs2
    rfl
  | .reno (alg := ha1) .., .cubic (alg := ha2) ..
  | .cubic (alg := ha2) .., .reno (alg := ha1) .. =>
    rw [ha1] at ha2; cases ha2
  | .cubic (idle_ok := hi1) (rto_ok := hr1) (restart_ok := hs1) ..,
    .cubic (idle_ok := hi2) (rto_ok := hr2) (restart_ok := hs2) .. =>
    rw [hi1, Result.ok.injEq] at hi2; subst hi2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hs1, Result.ok.injEq, Prod.mk.injEq] at hs2
    obtain ⟨rfl, rfl⟩ := hs2
    rfl

theorem restart_after_idle_to_run {self : conn.Conn B E} {now : U64} {res : Bool × conn.Conn B E}
    (h : output.Conn.restart_after_idle iR iM eR eM self now = ok res) :
    RestartAfterIdleRun iR iM eR eM self now res := by
  unfold output.Conn.restart_after_idle at h
  obtain ⟨idle, hidle, h1⟩ := Library.bind_ok_inv h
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
    exact .reno hidle hrto halg hc
  | Cubic =>
    rw [halg] at hmatch
    obtain ⟨⟨c2, cb⟩, hcb, h4⟩ := Library.bind_ok_inv hmatch
    simp only [uncurry_apply_pair] at h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h4)
    exact .cubic hidle hrto halg hcb

theorem restart_after_idle_of_run {self : conn.Conn B E} {now : U64} {res : Bool × conn.Conn B E}
    (run : RestartAfterIdleRun iR iM eR eM self now res) :
    output.Conn.restart_after_idle iR iM eR eM self now = ok res := by
  unfold output.Conn.restart_after_idle
  match run with
  | .reno (idle_ok := hidle) (rto_ok := hrto) (alg := halg) (restart_ok := hc) =>
    simp only [hidle, hrto, halg, hc, bind_ok, uncurry_apply_pair]
  | .cubic (idle_ok := hidle) (rto_ok := hrto) (alg := halg) (restart_ok := hcb) =>
    simp only [hidle, hrto, halg, hcb, bind_ok, uncurry_apply_pair]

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
  | .reno .. => exact ⟨_, _, rfl, rfl⟩
  | .cubic .. => exact ⟨_, _, rfl, rfl⟩

end TcpEffect
