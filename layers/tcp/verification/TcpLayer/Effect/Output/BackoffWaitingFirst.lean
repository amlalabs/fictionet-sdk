import FictionetLayerTcp.Groups.output_Conn_backoff_waiting_first
import Library

/-! # `Conn::backoff_waiting_first`, the one place proofs read it

`backoff_waiting_first` backs off the RTT estimator after a timeout on a
deferred first transmission, updates `recover := send.una` and
`ecn.reduced_until`, computes the next retransmit deadline from `rto_ms`,
clears `keep_alive_owed`, and when `idle_on` holds arms idle (firing
`keep_alive_due` and re-arming idle if `keep_alive_at` is reached).

`backoff_waiting_first_effect` states all three idle-tail outcomes as
`BackoffWaitingFirstRun`. This is the only file that unfolds
`output.Conn.backoff_waiting_first`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- New `ecn.reduced_until` chosen by `backoff_waiting_first`. -/
def backoffReducedUntil (self : conn.Conn B E) (syn : Bool) : U64 :=
  if syn && decide (self.incarnation.send.max = self.incarnation.send.iss) then
    core.num.U64.saturating_add self.incarnation.send.iss 1#u64
  else self.incarnation.send.max

/-- Row passed to `rto_ms` inside `backoff_waiting_first`. -/
abbrev backoffPreRto (self : conn.Conn B E) (syn : Bool) (t : fictionet_core.rtt.Tcp) :
    conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      congestion := { self.incarnation.congestion with recover := self.incarnation.send.una },
      rtt := t,
      ecn := { self.incarnation.ecn with reduced_until := backoffReducedUntil self syn } } }

/-- Row with `keep_alive_owed := No` and `retransmit := now.saturating_add rto`. -/
abbrev backoffArmed (self : conn.Conn B E) (now : U64) (syn : Bool)
    (t : fictionet_core.rtt.Tcp) (rto : U64) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      keep_alive_owed := .No,
      timers := { self.incarnation.timers with retransmit := core.num.U64.saturating_add now rto },
      congestion := { self.incarnation.congestion with recover := self.incarnation.send.una },
      rtt := t,
      ecn := { self.incarnation.ecn with reduced_until := backoffReducedUntil self syn } } }

/-- What a run of `backoff_waiting_first` answers. -/
inductive BackoffWaitingFirstRun (self : conn.Conn B E) (now : U64) (syn : Bool) :
    conn.Conn B E → Prop
  | idle_off {t : fictionet_core.rtt.Tcp} {rto : U64}
      (expire_ok : fictionet_core.rtt.Tcp.expire self.incarnation.rtt_config
        self.incarnation.rtt syn = ok t)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (backoffPreRto self syn t) = ok rto)
      (idle_false : alive.Conn.idle_on iR iM eR eM (backoffArmed self now syn t rto) = ok false) :
      BackoffWaitingFirstRun self now syn (backoffArmed self now syn t rto)
  | idle_quiet {t : fictionet_core.rtt.Tcp} {rto : U64} {self1 : conn.Conn B E}
      (expire_ok : fictionet_core.rtt.Tcp.expire self.incarnation.rtt_config
        self.incarnation.rtt syn = ok t)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (backoffPreRto self syn t) = ok rto)
      (idle_true : alive.Conn.idle_on iR iM eR eM (backoffArmed self now syn t rto) = ok true)
      (arm1_ok : alive.Conn.arm_idle iR iM eR eM (backoffArmed self now syn t rto) = ok self1)
      (ka_not_due : seq.reached self1.incarnation.keep_alive_at now = ok false) :
      BackoffWaitingFirstRun self now syn self1
  | idle_keep_alive {t : fictionet_core.rtt.Tcp} {rto : U64} {self1 self2 out : conn.Conn B E}
      (expire_ok : fictionet_core.rtt.Tcp.expire self.incarnation.rtt_config
        self.incarnation.rtt syn = ok t)
      (rto_ok : conn.Conn.rto_ms iR iM eR eM (backoffPreRto self syn t) = ok rto)
      (idle_true : alive.Conn.idle_on iR iM eR eM (backoffArmed self now syn t rto) = ok true)
      (arm1_ok : alive.Conn.arm_idle iR iM eR eM (backoffArmed self now syn t rto) = ok self1)
      (ka_due : seq.reached self1.incarnation.keep_alive_at now = ok true)
      (ka_ok : alive.Conn.keep_alive_due iR iM eR eM self1 now = ok self2)
      (arm2_ok : alive.Conn.arm_idle iR iM eR eM self2 = ok out) :
      BackoffWaitingFirstRun self now syn out

/-- `BackoffWaitingFirstRun` is deterministic. -/
theorem BackoffWaitingFirstRun.det {self : conn.Conn B E} {now : U64} {syn : Bool}
    {r1 r2 : conn.Conn B E}
    (h1 : BackoffWaitingFirstRun iR iM eR eM self now syn r1)
    (h2 : BackoffWaitingFirstRun iR iM eR eM self now syn r2) : r1 = r2 := by
  match h1, h2 with
  | .idle_off (expire_ok := he1) (rto_ok := hr1) ..,
    .idle_off (expire_ok := he2) (rto_ok := hr2) .. =>
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rfl
  | .idle_off (expire_ok := he1) (rto_ok := hr1) (idle_false := hi1),
    .idle_quiet (expire_ok := he2) (rto_ok := hr2) (idle_true := hi2) ..
  | .idle_off (expire_ok := he1) (rto_ok := hr1) (idle_false := hi1),
    .idle_keep_alive (expire_ok := he2) (rto_ok := hr2) (idle_true := hi2) ..
  | .idle_quiet (expire_ok := he2) (rto_ok := hr2) (idle_true := hi2) ..,
    .idle_off (expire_ok := he1) (rto_ok := hr1) (idle_false := hi1)
  | .idle_keep_alive (expire_ok := he2) (rto_ok := hr2) (idle_true := hi2) ..,
    .idle_off (expire_ok := he1) (rto_ok := hr1) (idle_false := hi1) =>
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hi1, Result.ok.injEq] at hi2; cases hi2
  | .idle_quiet (expire_ok := he1) (rto_ok := hr1) (arm1_ok := ha1) ..,
    .idle_quiet (expire_ok := he2) (rto_ok := hr2) (arm1_ok := ha2) .. =>
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [ha1, Result.ok.injEq] at ha2; exact ha2
  | .idle_quiet (expire_ok := he1) (rto_ok := hr1) (arm1_ok := ha1) (ka_not_due := hk1) ..,
    .idle_keep_alive (expire_ok := he2) (rto_ok := hr2) (arm1_ok := ha2) (ka_due := hk2) ..
  | .idle_keep_alive (expire_ok := he2) (rto_ok := hr2) (arm1_ok := ha2) (ka_due := hk2) ..,
    .idle_quiet (expire_ok := he1) (rto_ok := hr1) (arm1_ok := ha1) (ka_not_due := hk1) .. =>
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hk1, Result.ok.injEq] at hk2; cases hk2
  | .idle_keep_alive (expire_ok := he1) (rto_ok := hr1) (arm1_ok := ha1)
      (ka_ok := hka1) (arm2_ok := ha2_1) ..,
    .idle_keep_alive (expire_ok := he2) (rto_ok := hr2) (arm1_ok := ha2)
      (ka_ok := hka2) (arm2_ok := ha2_2) .. =>
    rw [he1, Result.ok.injEq] at he2; subst he2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hka1, Result.ok.injEq] at hka2; subst hka2
    rw [ha2_1, Result.ok.injEq] at ha2_2; exact ha2_2

private theorem reduced_step_eq (self : conn.Conn B E) (syn : Bool) :
    (if syn then
      if self.incarnation.send.max = self.incarnation.send.iss then
        ok (core.num.U64.saturating_add self.incarnation.send.iss 1#u64)
      else ok self.incarnation.send.max
    else ok self.incarnation.send.max) = ok (backoffReducedUntil self syn) := by
  unfold backoffReducedUntil
  cases syn with
  | false => simp
  | true =>
    by_cases h : self.incarnation.send.max = self.incarnation.send.iss <;> simp [h]

theorem backoff_waiting_first_to_run {self : conn.Conn B E} {now : U64} {syn : Bool}
    {out : conn.Conn B E}
    (h : output.Conn.backoff_waiting_first iR iM eR eM self now syn = ok out) :
    BackoffWaitingFirstRun iR iM eR eM self now syn out := by
  unfold output.Conn.backoff_waiting_first at h
  rw [reduced_step_eq self syn, bind_ok] at h
  obtain ⟨t, ht, h1⟩ := Library.bind_ok_inv h
  obtain ⟨rto, hrto, h2⟩ := Library.bind_ok_inv h1
  simp only [lift, bind_ok] at h2
  obtain ⟨b, hb, h3⟩ := Library.bind_ok_inv h2
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h3
    subst h3
    exact .idle_off ht hrto hb
  | true =>
    simp only [↓reduceIte] at h3
    obtain ⟨self1, ha1, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨b1, hb1, h5⟩ := Library.bind_ok_inv h4
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h5
      subst h5
      exact .idle_quiet ht hrto hb ha1 hb1
    | true =>
      simp only [↓reduceIte] at h5
      obtain ⟨self2, hka, ha2⟩ := Library.bind_ok_inv h5
      exact .idle_keep_alive ht hrto hb ha1 hb1 hka ha2

theorem backoff_waiting_first_of_run {self : conn.Conn B E} {now : U64} {syn : Bool}
    {out : conn.Conn B E}
    (run : BackoffWaitingFirstRun iR iM eR eM self now syn out) :
    output.Conn.backoff_waiting_first iR iM eR eM self now syn = ok out := by
  unfold output.Conn.backoff_waiting_first
  rw [reduced_step_eq self syn, bind_ok]
  match run with
  | .idle_off (expire_ok := ht) (rto_ok := hrto) (idle_false := hb) =>
    rw [ht, bind_ok, hrto, bind_ok]
    simp only [lift, bind_ok]
    rw [hb, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | .idle_quiet (expire_ok := ht) (rto_ok := hrto) (idle_true := hb)
      (arm1_ok := ha1) (ka_not_due := hb1) =>
    rw [ht, bind_ok, hrto, bind_ok]
    simp only [lift, bind_ok]
    rw [hb, bind_ok]
    simp only [↓reduceIte]
    rw [ha1, bind_ok, hb1, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | .idle_keep_alive (expire_ok := ht) (rto_ok := hrto) (idle_true := hb)
      (arm1_ok := ha1) (ka_due := hb1) (ka_ok := hka) (arm2_ok := ha2) =>
    rw [ht, bind_ok, hrto, bind_ok]
    simp only [lift, bind_ok]
    rw [hb, bind_ok]
    simp only [↓reduceIte]
    rw [ha1, bind_ok, hb1, bind_ok]
    simp only [↓reduceIte]
    rw [hka, bind_ok]
    exact ha2

/-- The effect lemma of `backoff_waiting_first`, the only proof that unfolds it. -/
theorem backoff_waiting_first_effect (self : conn.Conn B E) (now : U64) (syn : Bool)
    (out : conn.Conn B E) :
    output.Conn.backoff_waiting_first iR iM eR eM self now syn = ok out ↔
      BackoffWaitingFirstRun iR iM eR eM self now syn out :=
  ⟨backoff_waiting_first_to_run iR iM eR eM, backoff_waiting_first_of_run iR iM eR eM⟩

end TcpEffect
