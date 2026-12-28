import TcpLayer.Lemmas.Row.Recovery.Base.TimerStart

/-! # The timeouts a row counts take the time of their backoffs (RFC 9293 3.8.3 (a)) -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- The backoffs of the rule, from the RTO after `m` timeouts on, are ours. -/
theorem rtoBackoffFrom_eq (n : Nat) : ∀ m : Nat,
    (backoffs m : Rat) + rtoBackoffFrom tcpEndpointConfig.rto (backoff m) n = backoffs (m + n) := by
  induction n with
  | zero => intro m; simp [rtoBackoffFrom]
  | succ n next =>
    intro m
    have doubled : min (2 * (backoff m : Rat)) 60000 = backoff (m + 1) := by
      rw [backoff_succ, min_comm]
      push_cast
      rfl
    have rest := next (m + 1)
    simp only [rtoBackoffFrom, show tcpEndpointConfig.rto.cap = some 60000 from rfl, doubled]
    rw [show m + (n + 1) = m + 1 + n by omega, ← rest, backoffs]
    push_cast
    ring

/-- At a timeout of the row's timer, the timeouts since the start of the stall took the time of their backoffs. -/
theorem RunsWhole.takesTime {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg} (whole : RunsWhole row inc)
    (armed : row.timers.retransmit ≠ seq.FAR) {now : Nat} (due : row.timers.retransmit.val ≤ now)
    (past : row.retrans.retry_since.val ≤ now) :
    (row.retrans.retry_since.val : Rat) + rtoBackoffFrom tcpEndpointConfig.rto tcpEndpointConfig.rto.floor
      (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) + 1) ≤
        (now : Rat) + tcpEndpointConfig.rto.floor := by
  have same := rtoBackoffFrom_eq
    (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) + 1) 0
  rw [Nat.zero_add, show backoffs 0 = 0 from rfl, Nat.cast_zero, zero_add] at same
  rw [show tcpEndpointConfig.rto.floor = ((backoff 0 : Nat) : Rat) from rfl, same]
  have took : row.retrans.retry_since.val + backoffs
      (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) + 1) ≤ now + backoff 0 := by
    rcases Nat.eq_zero_or_pos (retransmissionTimeouts inc.agreed (entries inc.log)
        (UInt32.ofNat row.send.una.val)) with none_ | counted
    · rw [none_]
      simp only [backoffs]
      omega
    · obtain ⟨doubled, t, -, before, ran⟩ := whole counted
      have := ran armed
      have first : backoff 0 = 1000 := rfl
      simp only [backoffs]
      omega
  exact_mod_cast took

end TcpLayerTopRowRecovery
