import TcpProtoSpec.Endpoint

/-! # TcpLayerAckStay: the acknowledgment premise of the congestion-avoidance clauses

`CaPerRttOk` and the repair-growth clause of `LossRecoveryOk` count a send only
for an ACK whose position stayed outstanding from the send to the ACK. These
lemmas move that premise between logs that agree on their first `j + 1`
entries. -/

open TcpProtoSpec
set_option autoImplicit false

namespace TcpLayerAckStay

/-- The acknowledgment premise of the congestion-avoidance clauses (the
position stayed outstanding from send `i` to ACK `j`, and the ACK covers it)
reads only the first `j + 1` entries. -/
theorem ackStay_congr {M : Type} {a : Agreed} {tr tr' : List (Entry M)} {s : Segment} {i j : Nat}
    (htk : ∀ k, k ≤ j + 1 → tr'.take k = tr.take k) :
    (∃ y, occupies s y = true ∧
      (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr'.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr'.take (j + 1)))).una = true) ↔
    (∃ y, occupies s y = true ∧
      (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) := by
  constructor <;> rintro ⟨y, h1, h2, h3⟩ <;> refine ⟨y, h1, fun k hk1 hk2 => ?_, ?_⟩
  · rw [← htk k (by omega)]; exact h2 k hk1 hk2
  · rw [← htk (j + 1) (Nat.le_refl _)]; exact h3
  · rw [htk k (by omega)]; exact h2 k hk1 hk2
  · rw [htk (j + 1) (Nat.le_refl _)]; exact h3

/-- `ackStay_congr` for a log extended at its end past `j + 1`. -/
theorem ackStay_append {M : Type} {a : Agreed} {tr es : List (Entry M)} {s : Segment} {i j : Nat}
    (hj : j < tr.length) :
    (∃ y, occupies s y = true ∧
      (∀ k, i < k → k ≤ j → outstanding (sndState a (proj ((tr ++ es).take k))) y = true) ∧
      lt32 y (sndState a (proj ((tr ++ es).take (j + 1)))).una = true) ↔
    (∃ y, occupies s y = true ∧
      (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) :=
  ackStay_congr (fun k hk => List.take_append_of_le_length (by omega))

end TcpLayerAckStay
