import Mptcp.Facts.Reactions
import Mptcp.Spec.Liveness

section

set_option autoImplicit false
namespace MptcpSpec.Liveness
open MptcpSpec MptcpSpec.Reactions
/-- Once B's ACK arrives the subflow is ESTABLISHED, and it stays so
(§3.2). -/
theorem join_establishes (ackFromB : ℕ → Bool) (hfair : ∃ n, ackFromB n = true) :
    ∃ n, ∀ m, n ≤ m → joinState ackFromB m = .established := by
  obtain ⟨n, hn⟩ := hfair
  refine ⟨n + 1, fun m hm => ?_⟩
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hmn : m = n
    · subst hmn
      simp [joinState, joinInitiatorStep, hn]
      split <;> rfl
    · have := ih (by omega)
      simp [joinState, this, joinInitiatorStep]

/-- Before B's ACK the subflow stays PRE_ESTABLISHED and A sends no data on
it (§3.2: "It is not permissible to send data while in the PRE_ESTABLISHED
state"). -/
theorem join_waits (ackFromB : ℕ → Bool) (n : ℕ) (h : ∀ m, m < n → ackFromB m = false) :
    joinState ackFromB n = .preEstablished ∧
      ∀ payload, PreEstablishedSendOk (joinState ackFromB n) payload → payload = [] := by
  have hs : joinState ackFromB n = .preEstablished := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp [joinState, ih (fun m hm => h m (by omega)), joinInitiatorStep, h n (by omega)]
  exact ⟨hs, fun payload hp => hp hs⟩

/-- The premise can hold: B acknowledges the third packet on its second
segment. -/
theorem join_establishes_example :
    joinState (fun n => n == 1) 1 = .preEstablished ∧ joinState (fun n => n == 1) 2 = .established := by
  decide

/-- Option A's timer actions: every allowed action is a retransmission
below the limit and a RST at it, so a run of timer expiries in which each
one retransmits again ends within the limit (§3.5). -/
theorem fastClose_ends (peerKey : UInt64) (limit : Nat) (action : ℕ → Reply)
    (h : ∀ n, FastCloseTimeoutOk peerKey n limit (action n)) :
    ∃ n, n ≤ limit ∧ ∃ opts, action n = .rst opts ∧ MptcpOption.fastClose peerKey ∈ opts := by
  refine ⟨limit, le_rfl, ?_⟩
  have := h limit
  revert this
  cases action limit with
  | segment f opts => intro hs; exact absurd hs.1 (Nat.lt_irrefl _)
  | rst opts => intro hs; exact ⟨opts, rfl, hs.2⟩

/-- A run that meets the premise with the limit `fastCloseRetransmissions`:
retransmit below it, RST at it. -/
theorem fastClose_ends_example (peerKey : UInt64) :
    ∀ n, FastCloseTimeoutOk peerKey n fastCloseRetransmissions
      (if n < fastCloseRetransmissions then .segment ⟨false, true, false⟩ [.fastClose peerKey]
       else .rst [.fastClose peerKey]) := by
  intro n
  by_cases hn : n < fastCloseRetransmissions
  · simp only [hn, ↓reduceIte]; exact ⟨hn, rfl, rfl, rfl, by simp⟩
  · simp only [hn, ↓reduceIte]; exact ⟨by omega, by simp⟩

end MptcpSpec.Liveness

end
