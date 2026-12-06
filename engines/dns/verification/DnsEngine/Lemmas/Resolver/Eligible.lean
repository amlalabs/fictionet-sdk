import FictionetEngineDns
import DnsEngine.Effect.Lookup.Eligible
import DnsEngine.Effect.Retry.RetryTcp

/-! # Which servers a lookup may send to

`eligible_eq_sent` states `lookup::eligible` (RFC 1035 7.1, `eligibleServers`)
in the sends a row counts (`sentOn`); `tcpPref` is the server a TCP retry
waits for, and `tcpPref_eq` says it is the one `retryTcp` prefers. All read
`lookup::eligible` through `DnsEffect.Lookup.eligible_eq`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineRetry

variable {S A : Std.Usize}

/-- The sends to server `j` a row counts on transport `tcp`: none past the table. -/
def sentOn (p : Pending S A) (j : Std.Usize) (tcp : Bool) : Nat :=
  if tcp then (p.tcp_sends.val.getD j.val 0#u32).val else (p.udp_sends.val.getD j.val 0#u32).val

/-- RFC 1035 7.1 (`eligibleServers`): server `j` is not removed and was sent
to fewer than `retry` times on the row's transport. -/
theorem eligible_eq_sent (p : Pending S A) (j : Std.Usize) (retry : Std.U32) :
    lookup.eligible p j retry =
      ok (decide (¬ (j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1) ∧
        sentOn p j p.tcp < retry.val)) := by
  rw [DnsEffect.Lookup.eligible_eq]
  congr 1
  unfold DnsEffect.Lookup.eligibleAt DnsEffect.Lookup.removedBit
  have hs : (DnsEffect.Lookup.sendsAt p j.val p.tcp).val = sentOn p j p.tcp := by
    unfold sentOn DnsEffect.Lookup.sendsAt; cases p.tcp <;> rfl
  by_cases hr : j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1
  · rw [decide_eq_true hr]; simp [hr]
  · rw [decide_eq_false hr]
    simp only [Bool.not_false, Bool.true_and, hr, not_false_eq_true, true_and]
    apply decide_eq_decide.mpr
    rw [← hs]
    constructor <;> intro h <;> scalar_tac

/-- The server a TCP retry waits for (`retryTcp`, board ruling (ii)): the one
that truncated while it is eligible over TCP, otherwise none. -/
def tcpPref (p : Pending S A) (server : Std.Usize) (retry : Std.U32) : Option Std.U8 :=
  if ¬ (server.val < 64 ∧ p.removed.val / 2 ^ server.val % 2 = 1) ∧ sentOn p server true < retry.val
  then some (UScalar.cast .U8 server) else none

/-- Whether server `server` is eligible over TCP (`tcpPref`'s test). -/
def tcpOk (p : Pending S A) (server : Std.Usize) (retry : Std.U32) : Bool :=
  decide (¬ (server.val < 64 ∧ p.removed.val / 2 ^ server.val % 2 = 1) ∧
    sentOn p server true < retry.val)

/-- `retryTcp`'s eligibility test of the row switched to TCP. -/
theorem eligible_tcp (p : Pending S A) (server : Std.Usize) (retry : Std.U32) :
    lookup.eligible (DnsEffect.Retry.retryTcpSwitched p) server retry = ok (tcpOk p server retry) :=
  eligible_eq_sent _ server retry

/-- The server `retryTcp` prefers is `tcpPref`. -/
theorem tcpPref_eq (p : Pending S A) (server : Std.Usize) (retry : Std.U32) :
    DnsEffect.Retry.retryTcpPreferred (tcpOk p server retry) server = tcpPref p server retry := by
  unfold DnsEffect.Retry.retryTcpPreferred tcpPref tcpOk
  by_cases hc : ¬ (server.val < 64 ∧ p.removed.val / 2 ^ server.val % 2 = 1) ∧
      sentOn p server true < retry.val
  · rw [decide_eq_true hc]
    split_ifs <;> first | rfl | contradiction
  · rw [decide_eq_false hc]
    split_ifs <;> first | rfl | contradiction

end DnsEngineRetry
