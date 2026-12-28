import FictionetLayerTcp.Groups.arrive_Conn_sample_sent
import Library
import TcpLayer.Effect.Arrive.ObserveRtt

/-! # `Conn::sample_sent`, the one place proofs read it

The RTT sample of a segment that went once, at `sentAt` (RFC 6298 section 3,
RFC 9293 MUST-18): the time since is observed (`observed`, `observe_rtt`) and
answered, unless the clock reads earlier than the sending (`early`, answering
`NO_RTT`). `sample_sent_effect` states a run as `SampleSentRun`; it is the only
proof that unfolds `arrive.Conn.sample_sent`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The observation of a segment sent once, at `sentAt`, and acknowledged now. -/
def sentSample (x : conn.Conn B E) (sentAt : U64) : fictionet_core.rtt.TcpSample :=
  { sent_at := sentAt, acknowledged_at := x.now, retransmitted := false,
    timestamp_disambiguated := false }

/-- A run of `sample_sent`. -/
inductive SampleSentRun (x : conn.Conn B E) (sentAt : U64) : U64 → conn.Conn B E → Prop
  /-- The clock reads before the sending: no sample (`NO_RTT`). -/
  | early (before : x.now < sentAt) : SampleSentRun x sentAt congestion.NO_RTT x
  /-- The time since the sending is observed, and answered. -/
  | observed {r : U64} {d : conn.Conn B E} (after : ¬ x.now < sentAt)
      (observe : arrive.Conn.observe_rtt iR iM eR eM x (sentSample x sentAt) = ok (r, d)) :
      SampleSentRun x sentAt r d

/-- The effect lemma of `Conn::sample_sent`. -/
theorem sample_sent_effect (x d : conn.Conn B E) (sentAt r : U64) :
    arrive.Conn.sample_sent iR iM eR eM x sentAt = ok (r, d) ↔
      SampleSentRun iR iM eR eM x sentAt r d := by
  unfold arrive.Conn.sample_sent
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
    | early before => rw [ite_eq_left before]
    | observed after observe => rw [ite_eq_right after]; exact observe

variable {iR iM eR eM}

/-- What such a sample changes: the RTT estimator, the least sample and the mark of the last
measurement. -/
theorem SampleSentRun.changes {x d : conn.Conn B E} {sentAt r : U64}
    (h : SampleSentRun iR iM eR eM x sentAt r d) :
    ∃ t m k, d = { x with
      incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.karn.measured := k } := by
  cases h with
  | early => exact ⟨_, _, _, rfl⟩
  | observed _ observe => exact observe_rtt_frame iR iM eR eM _ _ _ _ observe

end TcpEffect
