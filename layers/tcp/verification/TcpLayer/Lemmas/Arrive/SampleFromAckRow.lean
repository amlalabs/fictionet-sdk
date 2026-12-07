import FictionetLayerTcp
import TcpLayer.Effect.Arrive.SampleFromAck

/-! # The row `sample_from_ack` leaves

An ACK's RTT sample (`sample_from_ack`, read through `sample_from_ack_effect`)
changes the estimator, the least sample, Karn's flag and, through HyStart++'s
round and sample (RFC 9406 section 4.2), the congestion state, which becomes
`hyAcked` of the old one. Karn's flag stays on exactly when it was on, the ACK
does not reach the timed segment and Timestamps are off (RFC 6298 section 3).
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
when it was on, past SEG.ACK, with Timestamps off. -/
theorem sample_from_ack_row (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    ∃ (t : fictionet_core.rtt.Tcp) (m : Option U64) (kact : Bool) (r : Option U64),
      d = { x with
        incarnation.rtt := t, incarnation.min_rtt_sample := m,
        incarnation.karn := { x.incarnation.karn with active := kact },
        incarnation.congestion :=
          TcpEffect.hyAcked x.incarnation.congestion ack x.incarnation.send.max r } ∧
      (kact = true ↔ x.incarnation.karn.active = true ∧ ack.val < x.incarnation.karn.seq.val ∧
        x.incarnation.agreed.stamps = .Off) := by
  obtain ⟨r, hr⟩ := TcpEffect.sample_from_ack_congestion iR iM eR eM x d stamps ack h
  refine ⟨d.incarnation.rtt, d.incarnation.min_rtt_sample, d.incarnation.karn.active, r, ?_, ?_⟩
  · rw [← hr]
    cases (TcpEffect.sample_from_ack_effect iR iM eR eM x d stamps ack).mp h with
    | echoed _ _ sample =>
      obtain ⟨_, _, _, rfl⟩ := TcpEffect.sample_changes iR iM eR eM _ _ _ sample
      rfl
    | unechoed => rfl
    | timed _ _ _ sample =>
      obtain ⟨_, _, _, rfl⟩ := TcpEffect.sample_karn_changes iR iM eR eM _ _ sample
      rfl
    | untimed => rfl
  · cases (TcpEffect.sample_from_ack_effect iR iM eR eM x d stamps ack).mp h with
    | echoed on _ sample =>
      obtain ⟨_, _, _, rfl⟩ := TcpEffect.sample_changes iR iM eR eM _ _ _ sample
      constructor
      · intro k; cases k
      · intro h; obtain ⟨_, _, off⟩ := h; rw [on] at off; cases off
    | unechoed on _ =>
      constructor
      · intro k; cases k
      · intro h; obtain ⟨_, _, off⟩ := h; rw [on] at off; cases off
    | timed _ _ reached sample =>
      obtain ⟨_, _, _, rfl⟩ := TcpEffect.sample_karn_changes iR iM eR eM _ _ sample
      constructor
      · intro k; cases k
      · intro h
        obtain ⟨_, beyond, _⟩ := h
        have : x.incarnation.karn.seq.val ≤ ack.val := reached
        omega
    | untimed off skip =>
      show x.incarnation.karn.active = true ↔ _
      refine ⟨fun k => ⟨k, ?_, off⟩, fun h => h.1⟩
      rcases skip with s | s
      · rw [k] at s; cases s
      · exact s

end TcpLayerArriveSample
