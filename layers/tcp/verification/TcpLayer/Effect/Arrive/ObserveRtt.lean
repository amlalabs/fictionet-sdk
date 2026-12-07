import FictionetLayerTcp
import Library
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Congestion.HystartSample

/-! # `Conn::observe_rtt`, the one place proofs read it

An RTT observation (RFC 6298 section 2) of `elapsed` ms, the time from the
observation's sending to its acknowledgment: the least sample so far takes
it (`leastSample`), HyStart++ counts it in its round (`hySampled`, RFC 9406
section 4.2), and the estimator observes it. `observe_rtt_effect` states a
run as `ObserveRttRun`; it is the only proof that unfolds
`arrive.Conn.observe_rtt`. `observe_rtt_frame` is the row as a frame: only
the estimator, the least sample and the HyStart++ state change.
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
      congestion := Congestion.hySampled x.incarnation.congestion elapsed, rtt := t,
      min_rtt_sample := some (leastSample x.incarnation.min_rtt_sample elapsed) } }

/-- A run of `observe_rtt`. -/
inductive ObserveRttRun (x : conn.Conn B E) (ob : fictionet_core.rtt.TcpSample) :
    conn.Conn B E → Prop
  /-- The elapsed time and the estimator's observation. -/
  | run {elapsed : U64} {t : fictionet_core.rtt.Tcp}
      (elapsedOf : ob.acknowledged_at - ob.sent_at = ok elapsed)
      (observe : fictionet_core.rtt.Tcp.observe x.incarnation.rtt_config x.incarnation.rtt ob = ok t) :
      ObserveRttRun x ob (observed x elapsed t)

/-- The effect lemma of `Conn::observe_rtt`. -/
theorem observe_rtt_effect (x d : conn.Conn B E) (ob : fictionet_core.rtt.TcpSample) :
    arrive.Conn.observe_rtt iR iM eR eM x ob = ok d ↔ ObserveRttRun x ob d := by
  unfold arrive.Conn.observe_rtt
  constructor
  · intro h
    obtain ⟨elapsed, he, h⟩ := Library.bind_ok_inv h
    obtain ⟨m, hm, h⟩ := Library.bind_ok_inv h
    obtain ⟨c, hc, h⟩ := Library.bind_ok_inv h
    obtain ⟨t, ht, h⟩ := Library.bind_ok_inv h
    rw [Congestion.hystart_sample_eq] at hc
    have em : m = leastSample x.incarnation.min_rtt_sample elapsed := by
      unfold leastSample
      cases hp : x.incarnation.min_rtt_sample with
      | none => simp only [hp] at hm; exact (Library.ok_inj hm).symm
      | some p => simp only [hp, min64_eq] at hm; exact (Library.ok_inj hm).symm
    rw [← Library.ok_inj h, ← Library.ok_inj hc, em]
    exact .run he ht
  · intro run
    cases run with
    | run elapsedOf observe =>
      rw [elapsedOf, bind_ok]
      unfold observed leastSample
      cases x.incarnation.min_rtt_sample with
      | none =>
        simp only [bind_ok, Congestion.hystart_sample_eq, observe]
      | some p =>
        simp only [min64_eq, bind_ok, Congestion.hystart_sample_eq, observe]

/-- What an observation changes: the estimator, the least sample and the
HyStart++ state. -/
theorem observe_rtt_frame (x d : conn.Conn B E) (ob : fictionet_core.rtt.TcpSample)
    (h : arrive.Conn.observe_rtt iR iM eR eM x ob = ok d) :
    ∃ t m s, d = { x with
      incarnation.rtt := t, incarnation.min_rtt_sample := m,
      incarnation.congestion.hystart := s } := by
  cases (observe_rtt_effect iR iM eR eM x d ob).mp h with
  | run elapsedOf observe =>
    rename_i elapsed t
    refine ⟨t, some (leastSample x.incarnation.min_rtt_sample elapsed),
      (Congestion.hySampled x.incarnation.congestion elapsed).hystart, ?_⟩
    unfold observed
    rw [Congestion.hySampled_frame]

end TcpEffect
