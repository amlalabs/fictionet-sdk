import TcpEngineRefines.Events.Acknowledgment

/-! # The challenge ACK (RFC 5961 sections 3.2, 4.2, 5.2 and 7)

An RST or SYN in the window but not exactly at RCV.NXT, or an ACK of data
never sent, is answered with a challenge ACK, at most `challengeLimit` per
`challengeInterval` milliseconds (section 7). `challenge_mid`: the
translated `challenge` is the spec's `challenge` in the middle of an
event, both when an ACK is sent and when the limit holds it back.

The engine tests `start + interval <= now` as `start <= now` and
`interval <= now - start`, so no sum is formed and the theorem holds for
every word (Astra 19:07 speedup 3).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 5961 section 7: the rate-limited challenge ACK. -/
theorem challenge_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (scale : t.receiveScale ≤ 14) (room : fx.length < 24) :
    ∃ s', rules.Tcp.challenge W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.challenge t).1 rel (fx ++ (TcpSpec.challenge t).2) := by
  have r := mid.body.tcb
  have hs := r.challengeStart
  have hi := r.challengeInterval
  have hc := r.challengeCount
  have hl := r.challengeLimit
  have hn := r.now
  obtain ⟨i, hi0, hiv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.now s.tcb.challenge_start)
  -- start + interval <= now, as the engine tests it without the sum.
  have fresh : ((decide (s.tcb.challenge_start ≤ s.tcb.now)) &&
      (decide (s.tcb.challenge_interval ≤ i))) =
      decide (t.challengeStart + t.challengeInterval ≤ t.now) := by
    have a : (s.tcb.challenge_start ≤ s.tcb.now) ↔ s.tcb.challenge_start.val ≤ s.tcb.now.val :=
      Iff.rfl
    have b : (s.tcb.challenge_interval ≤ i) ↔ s.tcb.challenge_interval.val ≤ i.val := Iff.rfl
    by_cases h : t.challengeStart + t.challengeInterval ≤ t.now
    · have h' : @LE.le Nat instLENat (t.challengeStart + t.challengeInterval) t.now := h
      have h1 : s.tcb.challenge_start ≤ s.tcb.now := by rw [a]; omega
      have h2 : s.tcb.challenge_interval ≤ i := by rw [b, hiv]; omega
      simp [h, h1, h2]
    · have h' : ¬ @LE.le Nat instLENat (t.challengeStart + t.challengeInterval) t.now := h
      have h3 : ¬ (s.tcb.challenge_start ≤ s.tcb.now ∧ s.tcb.challenge_interval ≤ i) := by
        rw [a, b, hiv]; omega
      simp only [h, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : s.tcb.challenge_start ≤ s.tcb.now
      · exact Or.inr fun h2 => h3 ⟨h1, h2⟩
      · exact Or.inl h1
  unfold rules.Tcp.challenge
  rw [hi0, bind_ok]
  by_cases hf : t.challengeStart + t.challengeInterval ≤ t.now
  · have hf' : (decide (s.tcb.challenge_start ≤ s.tcb.now) &&
        decide (s.tcb.challenge_interval ≤ i)) = true := by rw [fresh]; simpa using hf
    simp only [hf', ↓reduceIte, bind_ok]
    by_cases hlim : 0 < t.challengeLimit
    · have hl' : (0#u64 : U64) < s.tcb.challenge_limit := by
        show (0 : Nat) < s.tcb.challenge_limit.val; omega
      obtain ⟨one, hone, honev⟩ := TableProofs.ok_of_spec (U64.add_spec (x := 0#u64) (y := 1#u64)
        (by scalar_tac))
      simp only [hl', ↓reduceIte, hone, bind_ok]
      have r' : TcbRel { s.tcb with challenge_start := s.tcb.now, challenge_count := one }
          { t with challengeStart := t.now, challengeCount := 0 + 1 } :=
        { r with challengeStart := hn, challengeCount := by rw [honev]; rfl }
      have k : Keeps t { t with challengeStart := t.now, challengeCount := 0 + 1 } := by
        constructor <;> rfl
      obtain ⟨s', h, -, m⟩ := emit_acknowledgment_mid W (mid_tcb mid r' k (SendCursor.keep k fun h => h)) scale room
      refine ⟨s', h, ?_⟩
      simp only [TcpSpec.challenge, hf, decide_true, ↓reduceIte, hlim]
      exact m
    · have hl' : ¬ (0#u64 : U64) < s.tcb.challenge_limit := by
        show ¬ (0 : Nat) < s.tcb.challenge_limit.val; omega
      simp only [hl', ↓reduceIte]
      have r' : TcbRel { s.tcb with challenge_start := s.tcb.now, challenge_count := 0#u64 }
          { t with challengeStart := t.now, challengeCount := 0 } :=
        { r with challengeStart := hn, challengeCount := rfl }
      have k : Keeps t { t with challengeStart := t.now, challengeCount := 0 } := by
        constructor <;> rfl
      refine ⟨_, rfl, ?_⟩
      simp only [TcpSpec.challenge, hf, decide_true, ↓reduceIte, hlim, List.append_nil]
      exact mid_tcb mid r' k (SendCursor.keep k fun h => h)
  · have hf' : (decide (s.tcb.challenge_start ≤ s.tcb.now) &&
        decide (s.tcb.challenge_interval ≤ i)) = false := by rw [fresh]; simpa using hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte, bind_ok]
    by_cases hlim : t.challengeCount < t.challengeLimit
    · have hl' : s.tcb.challenge_count < s.tcb.challenge_limit := by
        show s.tcb.challenge_count.val < s.tcb.challenge_limit.val; omega
      obtain ⟨c1, hc1, hc1v⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := s.tcb.challenge_count) (y := 1#u64) (by scalar_tac))
      simp only [hl', ↓reduceIte, hc1, bind_ok]
      have r' : TcbRel { s.tcb with challenge_start := s.tcb.challenge_start, challenge_count := c1 }
          { t with challengeStart := t.challengeStart, challengeCount := t.challengeCount + 1 } :=
        { r with challengeCount := by rw [hc1v, hc]; rfl }
      have k : Keeps t
          { t with challengeStart := t.challengeStart, challengeCount := t.challengeCount + 1 } := by
        constructor <;> rfl
      obtain ⟨s', h, -, m⟩ := emit_acknowledgment_mid W (mid_tcb mid r' k (SendCursor.keep k fun h => h)) scale room
      refine ⟨s', h, ?_⟩
      simp only [TcpSpec.challenge, hf, decide_false, Bool.false_eq_true, ↓reduceIte, hlim]
      exact m
    · have hl' : ¬ s.tcb.challenge_count < s.tcb.challenge_limit := by
        show ¬ s.tcb.challenge_count.val < s.tcb.challenge_limit.val; omega
      simp only [hl', ↓reduceIte]
      let tc := s.tcb
      have r' : TcbRel { tc with challenge_start := tc.challenge_start, challenge_count := tc.challenge_count }
          { t with challengeStart := t.challengeStart, challengeCount := t.challengeCount } := r
      have k : Keeps t
          { t with challengeStart := t.challengeStart, challengeCount := t.challengeCount } := by
        constructor <;> rfl
      refine ⟨_, rfl, ?_⟩
      simp only [TcpSpec.challenge, hf, decide_false, Bool.false_eq_true, ↓reduceIte, hlim,
        List.append_nil]
      exact mid_tcb mid r' k (SendCursor.keep k fun h => h)

#print axioms challenge_mid

end TcpEngineRefines
