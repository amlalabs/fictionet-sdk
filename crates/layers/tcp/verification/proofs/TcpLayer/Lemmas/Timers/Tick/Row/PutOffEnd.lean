import TcpProtoSpec.PassiveRetryResendWitnesses

/-! # The user timeout ends a half-open connection whose resend was put off

The retransmission timer of a listener's <SYN,ACK> has expired and the layer
below has put the resend off, so the log holds the expiry and no second
<SYN,ACK>. The rules count expiries (`retransmissionTimeouts`), not segments
that left: they allow the end at the user timeout (`TimeoutCloseOk`) and ask
for its report (`UserTimeoutOk`).

The logs are those of `a_half_open_connection_ends_while_its_resend_waits_below`
(500 ms) and `a_resend_put_off_twice_ends_at_the_user_timeout` (1,500 ms). -/

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses TcpProtoSpec.PassiveRetryResendWitnesses

set_option autoImplicit false

namespace TcpLayerPutOffEnd

/-- User timeout `ms`, the expiry at 1 s with nothing sent at it, and the end at `t`. -/
def putOffEnd (ms t : Nat) : List (Entry Unit) :=
  utOpened ms ++ [.timerExpired 1000, .wire (.closed t .timeout), .report t .userTimeout]

/-- Between the expiry and the end nothing is sent. -/
theorem resend_never_left (ms t : Nat) :
    ((putOffEnd ms t).drop 3).all (fun e => match e with | .sent _ _ => false | _ => true) = true := rfl

private theorem allowed {ms t : Nat}
    (first : userTimeoutExpiredAt agreed ((putOffEnd ms t).take 3) 1000 = false)
    (answered : probesAnswered agreed (proj ((putOffEnd ms t).take 4)) = false)
    (setting : userTimeoutNow ((putOffEnd ms t).take 4) = some ms)
    (oldest : earliestRtoPosition agreed ((putOffEnd ms t).take 4) = some 5000)
    (counted : 0 < retransmissionTimeouts agreed ((putOffEnd ms t).take 4) 5000)
    (since : rtoStallSince agreed ((putOffEnd ms t).take 4) 5000 = some 0)
    (reported : inResponse (putOffEnd ms t) 4 5 = true) (out : ms ≤ t) :
    TimeoutCloseOk ecfg agreed (putOffEnd ms t) ∧ UserTimeoutOk agreed (putOffEnd ms t) := by
  have entry {i : Nat} {e : Entry Unit} (at_ : (putOffEnd ms t)[i]? = some e) :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    have : i < 6 := (List.getElem?_eq_some_iff.1 at_).1
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i t' c _ at_
    rcases entry at_ with rfl | rfl | rfl | rfl | rfl | rfl <;> cases at_
    exact Or.inr (Or.inr (Or.inl ⟨rfl, answered, ms, 5000, 0, setting, oldest, Or.inr counted, since, by omega⟩))
  · intro i t' at_ expired
    rcases at_ with at_ | at_ <;> rcases entry at_ with rfl | rfl | rfl | rfl | rfl | rfl <;> cases at_
    exact absurd (first.symm.trans expired) Bool.false_ne_true
  · intro i t' at_ _ _
    rcases entry at_ with rfl | rfl | rfl | rfl | rfl | rfl <;> cases at_
    exact ⟨5, t, rfl, Or.inl reported⟩

/-- The user timeout ran out before the expiry: the end comes at the expiry itself. -/
theorem ends_at_the_expiry :
    userTimeoutExpiredAt agreed ((putOffEnd 500 1000).take 4) 1000 = true ∧
      TimeoutCloseOk ecfg agreed (putOffEnd 500 1000) ∧ UserTimeoutOk agreed (putOffEnd 500 1000) :=
  ⟨by decide +kernel, allowed (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)⟩

/-- The user timeout runs out after the expiry: the end comes then. -/
theorem ends_at_the_user_timeout :
    userTimeoutExpiredAt agreed ((putOffEnd 1500 1500).take 4) 1500 = true ∧
      TimeoutCloseOk ecfg agreed (putOffEnd 1500 1500) ∧ UserTimeoutOk agreed (putOffEnd 1500 1500) :=
  ⟨by decide +kernel, allowed (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)⟩

/-- One millisecond before the user timeout has run out the rule does not call it expired. -/
theorem not_before_the_user_timeout :
    userTimeoutExpiredAt agreed ((putOffEnd 1500 1499).take 4) 1499 = false := by decide +kernel

end TcpLayerPutOffEnd
