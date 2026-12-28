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

/-- HyStart++'s count of a sample leaves Karn's timer alone. -/
theorem sampled_karn (y : conn.Conn B E) (pass : Bool) (r : U64) :
    (TcpEffect.sampled y pass r).incarnation.karn = y.incarnation.karn := by
  unfold TcpEffect.sampled
  split <;> rfl

/-- Karn's record after this end's own clock was asked: `measured` may move, and the timer stays
on exactly when it was on, past SEG.ACK. -/
theorem sample_own_clock_karn (x d : conn.Conn B E) (una ack r : U64)
    (h : arrive.Conn.sample_own_clock iR iM eR eM x una ack = ok (r, d)) :
    ∃ kact k, d.incarnation.karn = { x.incarnation.karn with active := kact, measured := k } ∧
      (kact = true ↔ x.incarnation.karn.active = true ∧ ack.val < x.incarnation.karn.seq.val) := by
  have skipped (skip : TcpEffect.KarnSkips x ack) :
      x.incarnation.karn.active = true ↔
        x.incarnation.karn.active = true ∧ ack.val < x.incarnation.karn.seq.val :=
    ⟨fun active => ⟨active, skip.resolve_left (by rw [active]; exact Bool.noConfusion)⟩, fun h => h.1⟩
  cases (TcpEffect.sample_own_clock_effect iR iM eR eM x d una ack r).mp h with
  | timed _ reached sample =>
    obtain ⟨_, _, k, rfl⟩ := ((TcpEffect.sample_karn_effect iR iM eR eM x d r).mp sample).changes
    exact ⟨false, k, rfl, ⟨nofun, fun h => absurd h.2 (Nat.not_lt.mpr reached)⟩⟩
  | passed skip | resent skip => exact ⟨_, _, rfl, skipped skip⟩
  | fresh skip _ _ _ sample =>
    obtain ⟨_, _, k, rfl⟩ := ((TcpEffect.sample_sent_effect iR iM eR eM x d _ r).mp sample).changes
    exact ⟨_, k, rfl, skipped skip⟩

/-- The row after `sample_from_ack`: the estimator, the least sample, Karn's
record and the congestion state (`hyAcked`) change; Karn's flag stays on exactly
when it was on, past SEG.ACK. -/
theorem sample_from_ack_row (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (una ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps una ack = ok d) :
    ∃ (t : fictionet_core.rtt.Tcp) (m : Option U64) (kact : Bool) (k : U64) (p : Bool) (r : Option U64),
      d = { x with
        incarnation.rtt := t, incarnation.min_rtt_sample := m,
        incarnation.karn := { x.incarnation.karn with active := kact, measured := k },
        incarnation.congestion :=
          TcpEffect.hyAcked x.incarnation.congestion ack x.incarnation.send.max p r } ∧
      (kact = true ↔ x.incarnation.karn.active = true ∧ ack.val < x.incarnation.karn.seq.val) := by
  obtain ⟨p, r, congestion⟩ := TcpEffect.sample_from_ack_congestion iR iM eR eM x d stamps una ack h
  obtain ⟨t, m, _, row⟩ := TcpEffect.sample_from_ack_changes iR iM eR eM x d stamps una ack h
  have ⟨kact, k, karn, kept⟩ : ∃ kact k,
      d.incarnation.karn = { x.incarnation.karn with active := kact, measured := k } ∧
      (kact = true ↔ x.incarnation.karn.active = true ∧ ack.val < x.incarnation.karn.seq.val) := by
    cases (TcpEffect.sample_from_ack_effect iR iM eR eM x d stamps una ack).mp h with
    | own _ sample =>
      rw [sampled_karn]
      exact sample_own_clock_karn iR iM eR eM (TcpEffect.rounded x ack _) _ una ack _ sample
    | echoed _ none _ _ sample =>
      obtain ⟨kact, _, karn, kept⟩ :=
        sample_own_clock_karn iR iM eR eM (TcpEffect.rounded x ack _) _ una ack _ none
      obtain ⟨_, _, k, rfl⟩ := TcpEffect.sample_changes iR iM eR eM _ _ _ _ sample
      rw [sampled_karn]
      exact ⟨kact, k, by simp only [karn]; rfl, kept⟩
  refine ⟨t, m, kact, k, p, r, ?_, kept⟩
  rw [← karn, ← congestion]
  conv_lhs => rw [row]
  rw [row]

end TcpLayerArriveSample
