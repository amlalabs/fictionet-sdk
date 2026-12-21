import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.ObserveRtt

/-! # `Conn::sample_karn`, the one place proofs read it

A non-Timestamp RTT sample by Karn's algorithm (RFC 6298 section 3, RFC 9293
MUST-18): the timer stops (`unkarned`), and the time from the timed
segment's sending to now is observed (`observed`, `observe_rtt`) and answered
unless the clock reads earlier than the sending (`early`, answering `NO_RTT`). `sample_karn_effect` states a
run as `SampleKarnRun`; it is the only proof that unfolds
`arrive.Conn.sample_karn`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with Karn's timer stopped. -/
def unkarned (x : conn.Conn B E) : conn.Conn B E :=
  { x with incarnation := { x.incarnation with karn := { x.incarnation.karn with active := false } } }

/-- The observation of the timed segment, sent at `karn.sent_at`, acknowledged now. -/
def karnSample (x : conn.Conn B E) : fictionet_core.rtt.TcpSample :=
  { sent_at := x.incarnation.karn.sent_at, acknowledged_at := x.now, retransmitted := false,
    timestamp_disambiguated := false }

/-- A run of `sample_karn`. -/
inductive SampleKarnRun (x : conn.Conn B E) : U64 → conn.Conn B E → Prop
  /-- The clock reads before the sending: the timer stops, no sample (`NO_RTT`). -/
  | early (before : x.now < x.incarnation.karn.sent_at) :
      SampleKarnRun x congestion.NO_RTT (unkarned x)
  /-- The time since the sending is observed, and answered. -/
  | observed {r : U64} {d : conn.Conn B E} (after : ¬ x.now < x.incarnation.karn.sent_at)
      (observe : arrive.Conn.observe_rtt iR iM eR eM (unkarned x) (karnSample x) = ok (r, d)) :
      SampleKarnRun x r d

/-- The effect lemma of `Conn::sample_karn`. -/
theorem sample_karn_effect (x d : conn.Conn B E) (r : U64) :
    arrive.Conn.sample_karn iR iM eR eM x = ok (r, d) ↔ SampleKarnRun iR iM eR eM x r d := by
  unfold arrive.Conn.sample_karn
  constructor
  · intro h
    split at h
    · rename_i before
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
      exact .early before
    · rename_i after
      exact .observed after h
  · intro run
    cases run with
    | early before => simp only [before, ↓reduceIte]; rfl
    | observed after observe => simp only [after, ↓reduceIte]; exact observe

/-- What a Karn sample changes: the RTT estimator, the least sample, HyStart++'s state and
Karn's timer, which stops. -/
theorem sample_karn_changes (x d : conn.Conn B E) (r : U64)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok (r, d)) :
    ∃ t m s, d = { x with
      incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.congestion.hystart := s,
      incarnation.karn.active := false } := by
  cases (sample_karn_effect iR iM eR eM x d r).mp h with
  | early => exact ⟨_, _, _, rfl⟩
  | observed _ observe =>
    obtain ⟨t, m, s, rfl⟩ := observe_rtt_frame iR iM eR eM _ _ _ _ observe
    exact ⟨t, m, s, rfl⟩

/-- A Karn sample leaves the congestion state alone. -/
theorem sample_karn_congestion (x d : conn.Conn B E) (r : U64)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok (r, d)) :
    d.incarnation.congestion = x.incarnation.congestion := by
  cases (sample_karn_effect iR iM eR eM x d r).mp h with
  | early => rfl
  | observed _ observe => exact (observe_rtt_congestion iR iM eR eM _ _ _ _ observe).trans rfl

end TcpEffect
