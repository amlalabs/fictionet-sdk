import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.HystartRound
import TcpLayer.Effect.Arrive.Sample
import TcpLayer.Effect.Arrive.SampleKarn

/-! # `Conn::sample_from_ack`, the one place proofs read it

The RTT sample of an ACK up to `ack` that advances SND.UNA. First HyStart++'s
round ends when the ACK passes it (`rounded`, `hyRound`, RFC 9406 section
4.2). Then, when the timed segment is covered (`karn.active` and `ack ≥
karn.seq`) and it was never resent, Karn's own-clock sample is taken (`timed`,
RFC 6298 section 3), even when Timestamps were agreed. Only otherwise, with
Timestamps agreed (RFC 7323 section 4.1), the echoed timestamp is sampled
(`echoed`) when the ACK carries one (`unechoed` when not), and nothing is
sampled without Timestamps (`untimed`).

`sample_from_ack_effect` states a run as `SampleFromAckRun`; it is the only
proof that unfolds `arrive.Conn.sample_from_ack`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row after HyStart++'s round on an ACK up to `ack`. -/
def rounded (x : conn.Conn B E) (ack : U64) : conn.Conn B E :=
  { x with incarnation := { x.incarnation with
      congestion := Congestion.hyRound x.incarnation.congestion ack x.incarnation.send.max } }

/-- A run of `sample_from_ack`. -/
inductive SampleFromAckRun (x : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64) :
    conn.Conn B E → Prop
  /-- Covered once-sent segment: Karn's own-clock sample. -/
  | timed {y : conn.Conn B E}
      (active : x.incarnation.karn.active = true)
      (reached : x.incarnation.karn.seq ≤ ack)
      (sample : arrive.Conn.sample_karn iR iM eR eM (rounded x ack) = ok y) :
      SampleFromAckRun x stamps ack y
  /-- No covered Karn marker, Timestamps agreed, and an echo carried: the echo is sampled. -/
  | echoed {value echo : U32} {y : conn.Conn B E}
      (skip : x.incarnation.karn.active = false ∨ ack < x.incarnation.karn.seq)
      (on : x.incarnation.agreed.stamps = .On)
      (carried : stamps = some (value, echo))
      (sample : arrive.Conn.sample iR iM eR eM (rounded x ack) echo = ok y) :
      SampleFromAckRun x stamps ack y
  /-- No covered Karn marker, Timestamps agreed, and no echo: no sample. -/
  | unechoed
      (skip : x.incarnation.karn.active = false ∨ ack < x.incarnation.karn.seq)
      (on : x.incarnation.agreed.stamps = .On) (none : stamps = none) :
      SampleFromAckRun x stamps ack (rounded x ack)
  /-- No covered Karn marker and no Timestamps: no sample. -/
  | untimed
      (skip : x.incarnation.karn.active = false ∨ ack < x.incarnation.karn.seq)
      (off : x.incarnation.agreed.stamps = .Off) :
      SampleFromAckRun x stamps ack (rounded x ack)

/-- The effect lemma of `Conn::sample_from_ack`. -/
theorem sample_from_ack_effect (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64) :
    arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d ↔
      SampleFromAckRun iR iM eR eM x stamps ack d := by
  unfold arrive.Conn.sample_from_ack
  rw [Congestion.hystart_round_eq, bind_ok]
  by_cases go : (x.incarnation.karn.active && (ack >= x.incarnation.karn.seq)) = true
  · simp only [go, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at go
    constructor
    · intro h
      exact .timed go.1 go.2 h
    · intro r
      cases r with
      | timed _ _ sample => exact sample
      | echoed skip _ _ _ | unechoed skip _ _ | untimed skip _ =>
        rcases skip with s | s
        · rw [go.1] at s; cases s
        · have : ¬ x.incarnation.karn.seq.val ≤ ack.val := by
            have : ack.val < x.incarnation.karn.seq.val := s
            omega
          exact absurd go.2 this
  · simp only [go, Bool.false_eq_true, ↓reduceIte]
    have skip : x.incarnation.karn.active = false ∨ ack < x.incarnation.karn.seq := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at go
      cases ha : x.incarnation.karn.active
      · exact Or.inl rfl
      · right
        have h1 := go ha
        have : ¬ x.incarnation.karn.seq.val ≤ ack.val := h1
        show ack.val < x.incarnation.karn.seq.val
        omega
    have notTimed : ∀ (active : x.incarnation.karn.active = true) (reached : x.incarnation.karn.seq ≤ ack),
        False := fun active reached => by
      rcases skip with s | s
      · rw [active] at s; cases s
      · have : ack.val < x.incarnation.karn.seq.val := s
        have : x.incarnation.karn.seq.val ≤ ack.val := reached
        omega
    cases hs : x.incarnation.agreed.stamps with
    | On =>
      have e : ({ x.incarnation.agreed with stamps := conn.Stamps.On } : conn.Agreed) =
          x.incarnation.agreed := by rw [← hs]
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, e]
      cases stamps with
      | none =>
        constructor
        · intro h
          rw [← Library.ok_inj h]
          exact SampleFromAckRun.unechoed (iR := iR) (iM := iM) (eR := eR) (eM := eM) skip hs rfl
        · intro r
          cases r with
          | timed active reached => exact absurd reached (notTimed active)
          | echoed _ _ carried => cases carried
          | unechoed => rfl
          | untimed _ off => rw [hs] at off; cases off
      | some p =>
        obtain ⟨value, echo⟩ := p
        simp only [uncurry_apply_pair]
        constructor
        · intro h
          exact .echoed skip hs rfl h
        · intro r
          cases r with
          | timed active reached => exact absurd reached (notTimed active)
          | echoed _ _ carried sample =>
            cases carried
            exact sample
          | unechoed _ _ none => cases none
          | untimed _ off => rw [hs] at off; cases off
    | Off =>
      have e : ({ x.incarnation.agreed with stamps := conn.Stamps.Off } : conn.Agreed) =
          x.incarnation.agreed := by rw [← hs]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, e]
      constructor
      · intro h
        rw [← Library.ok_inj h]
        exact .untimed skip hs
      · intro r
        cases r with
        | timed active reached => exact absurd reached (notTimed active)
        | echoed _ on => rw [hs] at on; cases on
        | unechoed _ on => rw [hs] at on; cases on
        | untimed => rfl

/-- The congestion state after HyStart++'s round on an ACK up to `ack`, with
SND.NXT at `next`, and the ACK's RTT sample `r` of `elapsed` ms if one was taken. -/
def hyAcked (c : congestion.Congestion) (ack next : U64) (r : Option U64) : congestion.Congestion :=
  match r with
  | none => Congestion.hyRound c ack next
  | some elapsed => Congestion.hySampled (Congestion.hyRound c ack next) elapsed

/-- What a run does to the congestion state: HyStart++'s round, then the
sample if one was taken. -/
theorem sample_from_ack_congestion (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    ∃ r, d.incarnation.congestion =
      hyAcked x.incarnation.congestion ack x.incarnation.send.max r := by
  cases (sample_from_ack_effect iR iM eR eM x d stamps ack).mp h with
  | timed _ _ sample =>
    cases (sample_karn_effect iR iM eR eM _ _).mp sample with
    | early => exact ⟨none, rfl⟩
    | observed _ observe =>
      cases (observe_rtt_effect iR iM eR eM _ _ _).mp observe with
      | run => rename_i elapsed _ _ _; exact ⟨some elapsed, rfl⟩
  | echoed _ _ _ sample =>
    cases (sample_effect iR iM eR eM _ _ _).mp sample with
    | rejected => exact ⟨none, rfl⟩
    | observed _ _ observe =>
      cases (observe_rtt_effect iR iM eR eM _ _ _).mp observe with
      | run => rename_i elapsed _ _ _; exact ⟨some elapsed, rfl⟩
  | unechoed => exact ⟨none, rfl⟩
  | untimed => exact ⟨none, rfl⟩

/-- Only ssthresh and the HyStart++ state change, ssthresh never rises, and
when it changes HyStart++ has ended in congestion avoidance at cwnd. -/
theorem hyAcked_frame (c : congestion.Congestion) (ack next : U64) (r : Option U64) :
    hyAcked c ack next r =
      { c with ssthresh := (hyAcked c ack next r).ssthresh,
               hystart := (hyAcked c ack next r).hystart } ∧
    ((hyAcked c ack next r).ssthresh = c.ssthresh ∨
      ((hyAcked c ack next r).ssthresh = c.cwnd ∧ Congestion.hyStartOn c = true)) := by
  have fr := Congestion.hyRound_frame c ack next
  have ss := Congestion.hyRound_ssthresh c ack next
  cases r with
  | none => exact ⟨fr, ss⟩
  | some e =>
    show Congestion.hySampled (Congestion.hyRound c ack next) e = _ ∧ _
    have sf := Congestion.hySampled_frame (Congestion.hyRound c ack next) e
    set s := Congestion.hySampled (Congestion.hyRound c ack next) e with hs
    set h := Congestion.hyRound c ack next with hh
    have hss : s.ssthresh = h.ssthresh := by rw [sf]
    refine ⟨?_, (by rw [hss]; exact ss :
      s.ssthresh = c.ssthresh ∨ (s.ssthresh = c.cwnd ∧ Congestion.hyStartOn c = true))⟩
    calc s = { h with hystart := s.hystart } := sf
      _ = { c with ssthresh := s.ssthresh, hystart := s.hystart } := by
          rw [hss]
          conv_lhs => rw [fr]

/-- What `sample_from_ack` changes: the RTT estimator, the least sample, Karn's timer, and
the congestion state, of which HyStart++ changes ssthresh and its own state only
(`hyAcked_frame`). -/
theorem sample_from_ack_changes (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    ∃ t m k, d = { x with
      incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.karn := k,
      incarnation.congestion := d.incarnation.congestion } := by
  cases (sample_from_ack_effect iR iM eR eM x d stamps ack).mp h with
  | timed _ _ sample =>
    obtain ⟨t, m, s, rfl⟩ := sample_karn_changes iR iM eR eM _ _ sample
    exact ⟨t, m, _, rfl⟩
  | echoed _ _ _ sample =>
    obtain ⟨t, m, s, rfl⟩ := sample_changes iR iM eR eM _ _ _ sample
    exact ⟨t, m, _, rfl⟩
  | unechoed => exact ⟨_, _, _, rfl⟩
  | untimed => exact ⟨_, _, _, rfl⟩

/-- While HyStart++ is off, `hyAcked` changes nothing. -/
theorem hyAcked_of_off (c : congestion.Congestion) (ack next : U64) (r : Option U64)
    (off : Congestion.hyStartOn c = false) :
    hyAcked c ack next r = c := by
  unfold hyAcked
  rw [Congestion.hyRound_of_off c ack next off]
  cases r with
  | none => rfl
  | some e =>
    show Congestion.hySampled c e = c
    unfold Congestion.hySampled
    simp [off]

end TcpEffect
