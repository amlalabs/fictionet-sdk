import TcpLayer.Lemmas.Late.SynTimer

/-! # The RTO of a SYN before it is acknowledged

There are no RTT samples before the acknowledgment. A counted expiry doubles the timeout
up to the cap. No other entry changes it. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpLayerRtoWhole TcpProtoSpec.SendStream

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a : Agreed} {tr : List (Entry Message)}

/-- Whether this entry backs off the retransmission timer. -/
def synBackoff (a : Agreed) (pre : List (Entry Message)) : Entry Message → Bool
  | .timerExpired _ => (earliestRtoPosition a pre).isSome
  | _ => false

theorem syn_rto_step {p : RtoProfile} {cap : Rat} (capped : p.cap = some cap) {e : Entry Message}
    (noSample : e.isRtt = false) (young : (sndState a (proj (tr ++ [e]))).synAcked = false) :
    (rtoAfter p a (tr ++ [e])).backoffs = (rtoAfter p a tr).backoffs + (synBackoff a tr e).toNat ∧
      (rtoAfter p a (tr ++ [e])).rto =
        if synBackoff a tr e then min cap (2 * (rtoAfter p a tr).rto) else (rtoAfter p a tr).rto := by
  have notUp : established a (proj (tr ++ [e])) = false := by simp [established, young]
  rw [rtoAfter_snoc]
  cases e <;> simp_all [rtoStep, Entry.isRtt, synBackoff]
  split <;> simp_all

/-- Before a SYN is acknowledged, the RTO is the initial timeout doubled once for each backoff, up to the cap. -/
theorem syn_rto_eq {p : RtoProfile} {cap : Rat} (capped : p.cap = some cap) (initial : p.initial ≤ cap)
    (positive : 0 ≤ cap) (samples : ∀ e ∈ tr, e.isRtt = false)
    (young : (sndState a (proj tr)).synAcked = false) :
    wholeRto p a tr = (rtoAfter p a tr).rto ∧
      wholeRto p a tr = min cap (p.initial * 2 ^ (rtoAfter p a tr).backoffs) := by
  induction tr using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, ?_⟩
    change p.initial = min cap (p.initial * 2 ^ 0)
    rw [pow_zero, mul_one, min_eq_right initial]
  | append_singleton pre e ih =>
    have noSample := samples e (List.mem_append_right _ List.mem_cons_self)
    have prev := sndState_syn_unacked_take a (pre ++ [e]) young pre.length
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at prev
    obtain ⟨exact_, prior⟩ := ih (fun e inside => samples e (List.mem_append_left _ inside)) prev
    obtain ⟨count, rto⟩ := syn_rto_step capped noSample young
    have doubled (v : Rat) : min (2 * min cap v) cap = min cap (v * 2) := by
      rcases le_total cap v with large | small
      · rw [min_eq_left large, min_eq_right (by linarith), min_eq_left (by linarith)]
      · rw [min_eq_right small, min_comm, mul_comm 2]
    rw [wholeRto_snoc, capped, count, rto]
    cases fired : synBackoff a pre e with
    | true =>
      simp only [Bool.toNat_true, Nat.lt_succ_self, ↓reduceIte, Option.elim_some, pow_succ, ← mul_assoc]
      exact ⟨by rw [exact_, min_comm], prior ▸ doubled _⟩
    | false =>
      simp only [Bool.toNat_false, Nat.add_zero, lt_self_iff_false, ↓reduceIte]
      cases e <;> first | contradiction |
        (simp only [Bool.false_eq_true, ↓reduceIte, eq_self]; exact ⟨exact_, prior⟩)

end TcpLayerLate
