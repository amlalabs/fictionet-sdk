import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.ObserveRtt

/-! # `Conn::sample`, the one place proofs read it

An RTT sample from the echoed timestamp `echo` (RFC 7323 section 4.1): the
age of the echo on this end's timestamp clock, `tx_tsval - echo` with 32-bit
wrapping subtraction, is observed (`observed`, `observe_rtt`) when it is
below 2^31, and an older echo is not (`rejected`). `sample_effect` states a
run as `SampleRun`; it is the only proof that unfolds `arrive.Conn.sample`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The observation of an echo `echo` at the timestamp clock `tv`. -/
def echoSample (tv echo : U32) : fictionet_core.rtt.TcpSample :=
  { sent_at := 0#u64,
    acknowledged_at := core.convert.num.FromU64U32.from (core.num.U32.wrapping_sub tv echo),
    retransmitted := false, timestamp_disambiguated := true }

/-- A run of `sample`. -/
inductive SampleRun (x : conn.Conn B E) (echo : U32) : conn.Conn B E → Prop
  /-- The echo is 2^31 or more old: no sample. -/
  | rejected {tv : U32} (clock : conn.Conn.tx_tsval iR iM eR eM x = ok tv)
      (old : 2147483648#u32 ≤ core.num.U32.wrapping_sub tv echo) : SampleRun x echo x
  /-- The echo's age is observed. -/
  | observed {tv : U32} {d : conn.Conn B E} (clock : conn.Conn.tx_tsval iR iM eR eM x = ok tv)
      (fresh : core.num.U32.wrapping_sub tv echo < 2147483648#u32)
      (observe : arrive.Conn.observe_rtt iR iM eR eM x (echoSample tv echo) = ok d) :
      SampleRun x echo d

/-- The effect lemma of `Conn::sample`. -/
theorem sample_effect (x d : conn.Conn B E) (echo : U32) :
    arrive.Conn.sample iR iM eR eM x echo = ok d ↔ SampleRun iR iM eR eM x echo d := by
  unfold arrive.Conn.sample
  constructor
  · intro h
    obtain ⟨tv, clock, h⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rename_i old
      rw [← Library.ok_inj h]
      exact .rejected clock old
    · rename_i fresh
      exact .observed clock (by
        have : ¬ (core.num.U32.wrapping_sub tv echo).val ≥ 2147483648 := fresh
        show (core.num.U32.wrapping_sub tv echo).val < 2147483648
        omega) h
  · intro run
    cases run with
    | rejected clock old =>
      rw [clock, bind_ok]
      simp only [lift, bind_ok, ge_iff_le, old, ↓reduceIte]
    | observed clock fresh observe =>
      rename_i tv
      rw [clock, bind_ok]
      have notOld : ¬ (core.num.U32.wrapping_sub tv echo ≥ 2147483648#u32) := by
        have : (core.num.U32.wrapping_sub tv echo).val < 2147483648 := fresh
        intro h
        have : (core.num.U32.wrapping_sub tv echo).val ≥ 2147483648 := h
        omega
      simp only [lift, bind_ok, notOld, ↓reduceIte]
      exact observe

/-- What a sample changes: the RTT estimator, the least sample and HyStart++'s state. -/
theorem sample_changes (x d : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM x echo = ok d) :
    ∃ t m s, d = { x with
      incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.congestion.hystart := s } := by
  cases (sample_effect iR iM eR eM x d echo).mp h with
  | rejected => exact ⟨_, _, _, rfl⟩
  | observed _ _ observe => exact observe_rtt_frame iR iM eR eM _ _ _ observe

end TcpEffect
