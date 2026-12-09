import TcpProtoSpec.R1R2TimeWaitWitnesses

/-!
# Passive SYN retry: the <SYN,ACK> sent again

Witnesses for the arm of `RetransmitTimingOk` that lets a <SYN,ACK> the log owes resend
ISS at once. A passive open in SYN-RECEIVED that gets the peer's SYN again at IRS owes its
<SYN,ACK> again (`passiveSynRetry`), and the native stack sends it with no timer
(`passive_retry_caps_the_initial_window_when_the_second_syn_ack_is_sent`).

* **Positive.** The listener's log, the peer's SYN again at IRS (outside the window,
  answered), then the <SYN,ACK> again: accepted.
* **Negative.** The same <SYN,ACK> sent twice with no SYN in between: the second one owes
  nothing and no timer expired, so it is rejected.
-/

namespace TcpProtoSpec.PassiveRetryResendWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses
open TcpProtoSpec.R1R2TimeWaitWitnesses

private theorem inRange32_some' {lo : UInt32} {n : Nat} {y : UInt32}
    (h : inRange32 lo n y = true) : ∃ k < n, y = lo + UInt32.ofNat k := by
  unfold inRange32 at h
  rw [Option.any_eq_true] at h
  obtain ⟨d, hd, hlt⟩ := h
  refine ⟨d, of_decide_eq_true hlt, ?_⟩
  unfold SerialArithmetic.distance at hd
  split at hd
  · cases hd
    have hlo : lo.toNat < 4294967296 := lo.toNat_lt
    have hy : y.toNat < 4294967296 := y.toNat_lt
    have hm : SerialArithmetic.modulus SerialArithmetic.tcpBits = 4294967296 := rfl
    rw [hm]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat']
    have h2 : (2 : Nat) ^ 32 = 4294967296 := rfl
    rw [h2]
    omega
  · cases hd

/-- A segment of one octet at `lo` occupies `lo` only. -/
private theorem occupies_one {s : Segment} {y : UInt32} (hlen : s.segLen = 1)
    (h : occupies s y = true) : y = s.header.seq := by
  obtain ⟨k, hk, rfl⟩ := inRange32_some' h
  obtain rfl : k = 0 := by omega
  simp

/-- The peer's SYN again at IRS: outside the window, answered (`replyAck`). -/
def retrySyn : Rx :=
  mkRx 7 5000 0 fSyn 5001 (action := .replyAck) (verdict := .outsideWindow) (inWindow := false)

/-- The listener's log and the peer's SYN again. -/
def before : List (Entry Unit) := listenTr false false false ++ [.received retrySyn rMore]

/-- The listener's <SYN,ACK> again. -/
def synAckAgain : Tx := { lSynAck false with t := 8 }

def retryTr : List (Entry Unit) := before ++ [.sent synAckAgain sMore]

/-- The same <SYN,ACK> twice, with no SYN in between. -/
def dupTr : List (Entry Unit) := listenTr false false false ++ [.sent synAckAgain sMore]

theorem retry_is_passive :
    passiveSynRetry agreed (proj (listenTr false false false)) retrySyn = true := by
  decide +kernel

/-- The second <SYN,ACK> resends ISS, which is outstanding. -/
theorem resend_retransmits : retransmits agreed (proj before) synAckAgain.seg 1000 = true := by
  decide +kernel

/-- **Positive.** The <SYN,ACK> the retry owes goes at once. -/
theorem retry_resend_ok : RetransmitTimingOk rtoStd agreed retryTr := by
  intro pe hpe
  simp only [retryTr, before, listenTr, List.cons_append, List.nil_append, prefixes,
    prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · trivial
  · -- the first <SYN,ACK>: nothing of ours is outstanding before it
    intro _ y hy
    exfalso
    have noIss : (sndState agreed (proj ([.user 1 (.openPassive none), .user 2
        (.setTimestampOffer false), .received (lSyn false) rMore] : List (Entry Unit)))).iss =
        none := by
      decide +kernel
    simp [retransmits, outstanding, noIss] at hy
  · trivial
  · intro _ y hy
    have hy1 : y = synAckAgain.seg.header.seq := occupies_one (by decide +kernel)
      (by simp only [retransmits, Bool.and_eq_true] at hy; exact hy.1.2)
    subst hy1
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide +kernel, by decide +kernel, ?_⟩))))
    decide +kernel

theorem no_timer_entry (k t : Nat) : (listenTr false false false)[k]? ≠ some (.timerExpired t) := by
  intro hk
  have hlt : k < 4 := by
    have := (List.getElem?_eq_some_iff.mp hk).1
    simpa [listenTr] using this
  interval_cases k <;> simp [listenTr] at hk

theorem no_pmtu_entry (j : Nat) (t n : Nat) :
    (listenTr false false false)[j]? ≠ some (.wire (.pathMtuReduced t n)) := by
  intro hj
  have hlt : j < 4 := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simpa [listenTr] using this
  interval_cases j <;> simp [listenTr] at hj

/-- **Negative.** A second <SYN,ACK> that no SYN asked for, before the timer: rejected. -/
theorem duplicate_resend_rejected : ¬ RetransmitTimingOk rtoStd agreed dupTr := by
  intro h
  have h1 := h _ (by simp [prefixes, prefixesAux, dupTr, listenTr] :
    (listenTr false false false, Entry.sent synAckAgain sMore) ∈ prefixes dupTr)
  dsimp only at h1
  have h2 := h1 (by decide +kernel) 1000 (by decide +kernel)
  rcases h2 with ⟨ep, -⟩ | ⟨t0, r0, -, -, probe⟩ | ⟨j, t, n, hj, -⟩ | ⟨-, -, none⟩ |
      ⟨-, -, owed⟩ | ⟨k, t, -, hk, -⟩
  · revert ep; decide +kernel
  · obtain ⟨k, e, -, hk, -, hm, -⟩ := probe (by decide +kernel)
    cases e with
    | timerExpired t => exact no_timer_entry k t hk
    | _ => exact hm.elim
  · exact no_pmtu_entry j t n hj
  · revert none; decide +kernel
  · revert owed; decide +kernel
  · exact no_timer_entry k t hk

end TcpProtoSpec.PassiveRetryResendWitnesses
