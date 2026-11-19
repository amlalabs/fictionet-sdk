import TcpEngineRefines.Basic

/-! # RFC 5681 congestion control: the translated functions are the spec's

`new_ack`, `duplicate_ack`, `congestion_timeout` and `idle_restart` are
`TcpSpec.newAck`, `duplicateAck`, `congestionTimeout` and `idleRestart`
on the converted state, for every state and choice within the bounds
stated: octet counts below `2^62` and an MSS below `2^31`, so no machine
sum overflows. The engine stops taking input before a counter reaches
`2^62 - 2^34` (`Tcb::spent`), and an MSS is at most 65535.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines


/-- RFC 5681 sections 3.1 and 3.2 (`TcpSpec.newAck`). -/
theorem new_ack_spec (c : control.Congestion) (ch : control.Choice) (bc : Bool) (bytes : U64)
    (mss : c.mss.val < 2 ^ 31) (cwnd : c.cwnd.val < 2 ^ 62)
    (acked : c.bytes_acked.val < 2 ^ 62) (fresh : bytes.val < 2 ^ 62) :
    control.new_ack c ch bc bytes ⦃ r => cong r = TcpSpec.newAck (cong c) (choice ch) bc bytes.val ⦄ := by
  unfold control.new_ack
  by_cases zero : bytes.val = 0
  · have : bytes = 0#u64 := by scalar_tac
    simp [this, TcpSpec.newAck, cong]
  · have nonzero : ¬ bytes = 0#u64 := by intro h; apply zero; scalar_tac
    simp only [nonzero, ↓reduceIte]
    cases fr : c.fast_recovery
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases slow : c.cwnd.val < c.ssthresh.val ∨
          (c.cwnd.val = c.ssthresh.val ∧ ch.slow_start_at_threshold = true)
      · have cond : ((c.cwnd < c.ssthresh) || ((c.cwnd = c.ssthresh) && ch.slow_start_at_threshold)) = true := by
          rcases slow with h | ⟨h, s⟩
          · simp [show c.cwnd < c.ssthresh by scalar_tac]
          · simp [show c.cwnd = c.ssthresh by scalar_tac, s]
        simp only [cond, ↓reduceIte]
        step* by scalar_tac
        simp_all [cong, TcpSpec.newAck, choice]
      · have cond : ((c.cwnd < c.ssthresh) || ((c.cwnd = c.ssthresh) && ch.slow_start_at_threshold)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff]
          constructor
          · intro h; exact slow (Or.inl (by scalar_tac))
          · by_cases e : c.cwnd = c.ssthresh
            · right; cases s : ch.slow_start_at_threshold
              · rfl
              · exact absurd (Or.inr ⟨by scalar_tac, s⟩) slow
            · left; simpa using e
        simp only [cond, Bool.false_eq_true, ↓reduceIte]
        cases bc
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases cz : c.cwnd.val = 0
          · have : c.cwnd = 0#u64 := by scalar_tac
            simp only [this, ↓reduceIte]
            step* by scalar_tac
            simp_all [cong, TcpSpec.newAck, choice]
          · have : ¬ c.cwnd = 0#u64 := by intro h; apply cz; scalar_tac
            simp only [this, ↓reduceIte]
            step* by scalar_tac
            simp_all [cong, TcpSpec.newAck, choice]
        · simp only [↓reduceIte]
          step* by scalar_tac
          all_goals simp_all [cong, TcpSpec.newAck, choice]
          -- The text below cwnd: slow start and the cwnd step are both off.
          have notSlow : ¬(c.cwnd.val < c.ssthresh.val ∨
              c.cwnd.val = c.ssthresh.val ∧ ch.slow_start_at_threshold = true) := by
            rintro (h | ⟨h, s⟩)
            · omega
            · have := slow.2 h; simp_all
          have notStep : ¬ c.cwnd.val ≤ c.bytes_acked.val + bytes.val := by omega
          simp only [notSlow, notStep, ↓reduceIte]
    · simp [cong, TcpSpec.newAck, zero, fr]

/-- RFC 5681 section 3.2 (`TcpSpec.duplicateAck`). -/
theorem duplicate_ack_spec (c : control.Congestion) (ch : control.Choice) (flight : U64)
    (allow : Bool) (mss : c.mss.val < 2 ^ 31) (cwnd : c.cwnd.val < 2 ^ 62)
    (count : c.duplicate_acks.val < 2 ^ 62) (limited : c.limited_allowance.val < 2 ^ 62) :
    control.duplicate_ack c ch flight allow ⦃ r =>
      cong r = TcpSpec.duplicateAck (cong c) (choice ch) flight.val allow ⦄ := by
  unfold control.duplicate_ack
  step* by scalar_tac
  all_goals simp_all [cong, TcpSpec.duplicateAck, choice, TcpSpec.chosenThreshold]

/-- RFC 5681 section 3.1 (`TcpSpec.congestionTimeout`). -/
theorem congestion_timeout_spec (c : control.Congestion) (ch : control.Choice) (flight : U64)
    (mss : c.mss.val < 2 ^ 31) :
    control.congestion_timeout c ch flight ⦃ r =>
      cong r = TcpSpec.congestionTimeout (cong c) (choice ch) flight.val ⦄ := by
  unfold control.congestion_timeout
  step* by scalar_tac
  all_goals simp_all [cong, TcpSpec.congestionTimeout, choice, TcpSpec.chosenThreshold]

/-- RFC 5681 section 4.1 (`TcpSpec.idleRestart`). -/
theorem idle_restart_spec (c : control.Congestion) (ch : control.Choice) (idle rto : U64) :
    control.idle_restart c ch idle rto ⦃ r =>
      cong r = TcpSpec.idleRestart (cong c) (choice ch) idle.val rto.val ⦄ := by
  unfold control.idle_restart
  split
  · step* by scalar_tac
    have later : rto.val < idle.val := by scalar_tac
    simp_all [cong, TcpSpec.idleRestart, choice]
  · have notLater : ¬ rto.val < idle.val := by scalar_tac
    simp [cong, TcpSpec.idleRestart, notLater]

#print axioms new_ack_spec
#print axioms duplicate_ack_spec
#print axioms congestion_timeout_spec
#print axioms idle_restart_spec

end TcpEngineRefines
