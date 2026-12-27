import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.HyStartConstants
import TcpLayer.Effect.Congestion.HystartOn

/-! # `congestion::hystart_round`, the one place proofs read it

HyStart++'s rounds on an ACK up to `ack` with SND.NXT at `next` (RFC 9406
section 4.2), before the ACK's RTT sample (`hyRound`): while HyStart++ runs
and the ACK passes `windowEnd`, the round ends. After `CSS_ROUNDS` rounds of
CSS ssthresh becomes cwnd (congestion avoidance); otherwise the next round
starts. `hystart_round_eq` is the only proof that unfolds
`congestion.hystart_round`; the `hyRound_*` lemmas say what it keeps.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The state when the next round starts: `windowEnd` at `next`, the round's
minimum RTT moves to the last round's, and the count restarts; `rounds` is
the CSS rounds begun. -/
def nextRound (h : congestion.HyStart) (next rounds : U64) : congestion.HyStart :=
  { h with
    window_end := next, last_round_min_rtt := h.current_round_min_rtt,
    current_round_min_rtt := congestion.NO_RTT, rtt_sample_count := 0#u64,
    css_rounds := rounds }

/-- What `hystart_round` answers. -/
def hyRound (c : congestion.Congestion) (ack next : U64) : congestion.Congestion :=
  if !hyStartOn c || ack ≤ c.hystart.window_end then c
  else if c.hystart.css_baseline_min_rtt != congestion.NO_RTT then
    if h : congestion.CSS_ROUNDS ≤ c.hystart.css_rounds then { c with ssthresh := c.cwnd }
    else
      { c with
        hystart := nextRound c.hystart next
          (UScalar.ofNatCore (c.hystart.css_rounds.val + 1) (by
            have hv : c.hystart.css_rounds.val < 5 := by
              have := congestion.CSS_ROUNDS_val
              have : ¬ congestion.CSS_ROUNDS.val ≤ c.hystart.css_rounds.val := h
              omega
            simp; omega)) }
  else { c with hystart := nextRound c.hystart next c.hystart.css_rounds }

/-- The effect lemma of `congestion::hystart_round`. -/
theorem hystart_round_eq (c : congestion.Congestion) (ack next : U64) :
    congestion.hystart_round c ack next = ok (hyRound c ack next) := by
  unfold congestion.hystart_round
  rw [hystart_on_eq, bind_ok]
  unfold hyRound nextRound
  by_cases off : (!hyStartOn c || ack ≤ c.hystart.window_end) = true
  · have off' : ((¬ hyStartOn c = true) || ack ≤ c.hystart.window_end) = true := by
      simpa using off
    simp only [off, off', ↓reduceIte]
  have off' : ¬ (((¬ hyStartOn c = true) || ack ≤ c.hystart.window_end) = true) := by
    simpa using off
  simp only [off, off', Bool.false_eq_true, ↓reduceIte]
  by_cases css : (c.hystart.css_baseline_min_rtt != congestion.NO_RTT) = true
  · by_cases done : congestion.CSS_ROUNDS ≤ c.hystart.css_rounds
    · simp [css, done]
    · have hv : c.hystart.css_rounds.val < 5 := by
        have := congestion.CSS_ROUNDS_val
        have : ¬ congestion.CSS_ROUNDS.val ≤ c.hystart.css_rounds.val := done
        omega
      obtain ⟨r, hr, hrv⟩ := Library.add_ok c.hystart.css_rounds 1#u64
        (by simp [UScalar.max_def]; omega)
      simp only [css, done, Bool.true_and, decide_false, Bool.false_eq_true, ↓reduceIte,
        ↓reduceDIte, hr, bind_ok]
      congr 3
      exact UScalar.eq_of_val_eq (by rw [hrv]; rfl)
  · simp at css
    simp [css]

theorem hyRound_cwnd (c : congestion.Congestion) (ack next : U64) :
    (hyRound c ack next).cwnd = c.cwnd := by
  unfold hyRound; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem hyRound_mss (c : congestion.Congestion) (ack next : U64) :
    (hyRound c ack next).mss = c.mss := by
  unfold hyRound; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem hyRound_recovery (c : congestion.Congestion) (ack next : U64) :
    (hyRound c ack next).recovery = c.recovery := by
  unfold hyRound; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem hyRound_duplicate_acks (c : congestion.Congestion) (ack next : U64) :
    (hyRound c ack next).duplicate_acks = c.duplicate_acks := by
  unfold hyRound; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem hyRound_round_end (c : congestion.Congestion) (ack next : U64) :
    (hyRound c ack next).round_end = c.round_end := by
  unfold hyRound; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem hyRound_recover (c : congestion.Congestion) (ack next : U64) :
    (hyRound c ack next).recover = c.recover := by
  unfold hyRound; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem hyRound_repair (c : congestion.Congestion) (ack next : U64) :
    (hyRound c ack next).repair = c.repair := by
  unfold hyRound; split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- ssthresh stays, or HyStart++ ends in congestion avoidance with ssthresh
at cwnd, which was below it. -/
theorem hyRound_ssthresh (c : congestion.Congestion) (ack next : U64) :
    (hyRound c ack next).ssthresh = c.ssthresh ∨
      ((hyRound c ack next).ssthresh = c.cwnd ∧ hyStartOn c = true) := by
  unfold hyRound; split
  · exact Or.inl rfl
  · rename_i on
    split
    · split
      · exact Or.inr ⟨rfl, by simp at on; exact on.1⟩
      · exact Or.inl rfl
    · exact Or.inl rfl

/-- ssthresh never rises. -/
theorem hyRound_ssthresh_le (c : congestion.Congestion) (ack next : U64) :
    (hyRound c ack next).ssthresh.val ≤ c.ssthresh.val := by
  rcases hyRound_ssthresh c ack next with h | ⟨h, on⟩
  · rw [h]
  · rw [h]
    exact Nat.le_of_lt ((hyStartOn_true c).mp on).2.2

/-- Everything but ssthresh and the HyStart++ state stays. -/
theorem hyRound_frame (c : congestion.Congestion) (ack next : U64) :
    hyRound c ack next =
      { c with ssthresh := (hyRound c ack next).ssthresh,
               hystart := (hyRound c ack next).hystart } := by
  unfold hyRound; split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- While HyStart++ does not run, the round changes nothing. -/
theorem hyRound_of_off (c : congestion.Congestion) (ack next : U64) (off : hyStartOn c = false) :
    hyRound c ack next = c := by
  unfold hyRound
  simp [off]

end TcpEffect.Congestion
