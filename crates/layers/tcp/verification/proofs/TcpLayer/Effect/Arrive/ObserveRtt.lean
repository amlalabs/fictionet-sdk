import FictionetLayerTcp
import Library
import TcpLayer.Effect.Seq.Min64

/-! # `Conn::observe_rtt`, the one place proofs read it

An RTT observation (RFC 6298 section 2) of `elapsed` ms, the time from the
observation's sending to its acknowledgment: the least sample so far takes
it (`leastSample`), the estimator observes it, and Karn's measurement notes
how far this end had sent (`karn.measured`); the run answers `elapsed`,
which the caller hands to HyStart++ (RFC 9406 section 4.2).
`observe_rtt_effect` states a run as `ObserveRttRun`; it is the only proof
that unfolds `arrive.Conn.observe_rtt`. `observe_rtt_frame` is the row as a
frame: only the estimator, the least sample and that mark change.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The least RTT sample once `elapsed` is observed. -/
def leastSample (previous : Option U64) (elapsed : U64) : U64 :=
  match previous with
  | none => elapsed
  | some p => lesser p elapsed

/-- The row after an observation of `elapsed` ms that left the estimator at `t`. -/
def observed (x : conn.Conn B E) (elapsed : U64) (t : fictionet_core.rtt.Tcp) : conn.Conn B E :=
  { x with incarnation := { x.incarnation with
      rtt := t, min_rtt_sample := some (leastSample x.incarnation.min_rtt_sample elapsed),
      karn := { x.incarnation.karn with measured := x.incarnation.send.max } } }

/-- A run of `observe_rtt`. -/
inductive ObserveRttRun (x : conn.Conn B E) (ob : fictionet_core.rtt.TcpSample) :
    U64 → conn.Conn B E → Prop
  /-- The elapsed time, which the run answers, and the estimator's observation. -/
  | run {elapsed : U64} {t : fictionet_core.rtt.Tcp}
      (elapsedOf : ob.acknowledged_at - ob.sent_at = ok elapsed)
      (observe : fictionet_core.rtt.Tcp.observe x.incarnation.rtt_config x.incarnation.rtt ob = ok t) :
      ObserveRttRun x ob elapsed (observed x elapsed t)

/-- The effect lemma of `Conn::observe_rtt`. -/
theorem observe_rtt_effect (x d : conn.Conn B E) (ob : fictionet_core.rtt.TcpSample) (r : U64) :
    arrive.Conn.observe_rtt iR iM eR eM x ob = ok (r, d) ↔ ObserveRttRun x ob r d := by
  unfold arrive.Conn.observe_rtt
  constructor
  · intro h
    obtain ⟨elapsed, he, h⟩ := Library.bind_ok_inv h
    obtain ⟨m, hm, h⟩ := Library.bind_ok_inv h
    obtain ⟨t, ht, h⟩ := Library.bind_ok_inv h
    have em : m = leastSample x.incarnation.min_rtt_sample elapsed := by
      unfold leastSample
      cases hp : x.incarnation.min_rtt_sample with
      | none => simp only [hp] at hm; exact (Library.ok_inj hm).symm
      | some p => simp only [hp, min64_eq] at hm; exact (Library.ok_inj hm).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
    rw [em]
    exact .run he ht
  · intro run
    cases run with
    | run elapsedOf observe =>
      rw [elapsedOf, bind_ok]
      unfold observed leastSample
      cases x.incarnation.min_rtt_sample with
      | none =>
        simp only [bind_ok, observe]
      | some p =>
        simp only [min64_eq, bind_ok, observe]

/-- What an observation changes: the estimator, the least sample and the mark of the
last measurement. -/
theorem observe_rtt_frame (x d : conn.Conn B E) (ob : fictionet_core.rtt.TcpSample) (r : U64)
    (h : arrive.Conn.observe_rtt iR iM eR eM x ob = ok (r, d)) :
    ∃ t m k, d = { x with
      incarnation.rtt := t, incarnation.min_rtt_sample := m,
      incarnation.karn.measured := k } := by
  cases (observe_rtt_effect iR iM eR eM x d ob r).mp h with
  | run elapsedOf observe =>
    rename_i t
    exact ⟨t, some (leastSample x.incarnation.min_rtt_sample r),
      x.incarnation.send.max, rfl⟩

/-- An observation leaves the congestion state alone. -/
theorem observe_rtt_congestion (x d : conn.Conn B E) (ob : fictionet_core.rtt.TcpSample) (r : U64)
    (h : arrive.Conn.observe_rtt iR iM eR eM x ob = ok (r, d)) :
    d.incarnation.congestion = x.incarnation.congestion := by
  cases (observe_rtt_effect iR iM eR eM x d ob r).mp h with
  | run => rfl

end TcpEffect
