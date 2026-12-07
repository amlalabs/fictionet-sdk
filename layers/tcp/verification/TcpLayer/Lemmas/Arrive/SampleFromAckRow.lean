import FictionetLayerTcp
import TcpLayer.Effect.Arrive.SampleFromAck

/-! # The row `sample_from_ack` leaves

An ACK's RTT sample (`sample_from_ack`, read through `sample_from_ack_effect`)
changes the estimator, the least sample, Karn's flag and, through HyStart++'s
round and sample (RFC 9406 section 4.2), the congestion state, which becomes
`hyAcked` of the old one. Karn's flag stays on exactly when it was on and the
ACK does not reach the timed segment (RFC 6298 section 3).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerArriveSample

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row after `sample_from_ack`: the estimator, the least sample, Karn's
flag and the congestion state (`hyAcked`) change; Karn's flag stays on exactly
when it was on, past SEG.ACK. -/
theorem sample_from_ack_row (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    ∃ (t : fictionet_core.rtt.Tcp) (m : Option U64) (kact : Bool) (r : Option U64),
      d = { x with
        incarnation.rtt := t, incarnation.min_rtt_sample := m,
        incarnation.karn := { x.incarnation.karn with active := kact },
        incarnation.congestion :=
          TcpEffect.hyAcked x.incarnation.congestion ack x.incarnation.send.max r } ∧
      (kact = true ↔ x.incarnation.karn.active = true ∧ ack.val < x.incarnation.karn.seq.val) := by
  obtain ⟨r, hr⟩ := TcpEffect.sample_from_ack_congestion iR iM eR eM x d stamps ack h
  refine ⟨d.incarnation.rtt, d.incarnation.min_rtt_sample, d.incarnation.karn.active, r, ?_, ?_⟩
  · rw [← hr]
    cases (TcpEffect.sample_from_ack_effect iR iM eR eM x d stamps ack).mp h with
    | echoed _ _ _ sample =>
      obtain ⟨_, _, _, rfl⟩ := TcpEffect.sample_changes iR iM eR eM _ _ _ sample
      rfl
    | unechoed => rfl
    | timed _ _ sample =>
      obtain ⟨_, _, _, rfl⟩ := TcpEffect.sample_karn_changes iR iM eR eM _ _ sample
      rfl
    | untimed => rfl
  · cases (TcpEffect.sample_from_ack_effect iR iM eR eM x d stamps ack).mp h with
    | echoed skip _ _ sample =>
      obtain ⟨_, _, _, rfl⟩ := TcpEffect.sample_changes iR iM eR eM _ _ _ sample
      constructor
      · intro k
        rcases skip with s | s
        · dsimp only [TcpEffect.rounded] at k; rw [s] at k; cases k
        · exact ⟨k, s⟩
      · intro h
        exact h.1
    | unechoed skip _ _ =>
      constructor
      · intro k
        rcases skip with s | s
        · dsimp only [TcpEffect.rounded] at k; rw [s] at k; cases k
        · exact ⟨k, s⟩
      · intro h
        exact h.1
    | timed _ reached sample =>
      obtain ⟨_, _, _, rfl⟩ := TcpEffect.sample_karn_changes iR iM eR eM _ _ sample
      constructor
      · intro k; cases k
      · intro h
        have : x.incarnation.karn.seq.val ≤ ack.val := reached
        have := h.2
        omega
    | untimed skip =>
      show x.incarnation.karn.active = true ↔ _
      refine ⟨fun k => ⟨k, ?_⟩, fun h => h.1⟩
      rcases skip with s | s
      · rw [k] at s; cases s
      · exact s

end TcpLayerArriveSample
