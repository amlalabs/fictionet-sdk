import TcpLayer.Lemmas.Handshake.Tick.Trace.RtoAfterTickRtoLive
import TcpLayer.Lemmas.Row.Recovery.Base.HoldStart
import TcpLayer.Lemmas.Timers.Rto.Whole
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep

/-! # A timeout starts the retransmission timer again (RFC 6298 section 5.5 and 5.6) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTimerStart TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersRtoRfc (rtoBackoffEntries)

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}

/-- **`TimerStart` after a timeout**: the timer is set for the doubled timeout. -/
theorem TimerStart.of_timeout {now : U64} {cong : Option CongestionVars} {cut advised reported : Bool}
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ rtoBackoffEntries now.val cong cut advised reported)
    (waits : (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true)
    (whole : (row.rtt.rto.val : Rat) ≤
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc.agreed (entries inc.log))
    (doubled : row'.rtt.rto.val = min 60000 (2 * row.rtt.rto.val))
    (deadline : row'.timers.retransmit.val = min (now.val + row'.rtt.rto.val) seq.FAR.val)
    (since : row'.retrans.first_handoff = .Deferred → row'.retrans.retry_since.val ≤ now.val) :
    TimerStart row' inc' := by
  let rest : List (Entry Msg) := backoffRest now.val cong cut advised reported
  have kinds : ∀ e ∈ rest, e.isRtt = false := fun e member => by
    rcases restKind_of_mem member with ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
  have split : entries inc'.log = entries inc.log ++ .timerExpired now.val :: rest := by
    rw [log, rtoBackoffEntries_eq]
  have moved : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ .timerExpired now.val :: rest) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ [.timerExpired now.val]) := by
    rw [← rtoBackoffEntries_eq]
    exact rtoAfter_backoff _ _ _ _ _ _ _ _
  have quiet : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ .timerExpired now.val :: rest) =
      rtoAfter tcpEndpointConfig.rto inc.agreed
        (entries inc.log ++ .timerExpired now.val :: rest.takeWhile Entry.isReaction) := by
    rw [moved, List.append_cons (entries inc.log) (.timerExpired now.val) (rest.takeWhile _)]
    exact (rtoAfter_reactions fun e member =>
      ⟨List.all_eq_true.mp List.all_takeWhile e member, kinds e ((List.takeWhile_prefix _).subset member)⟩).symm
  have below : (row'.rtt.rto.val : Rat) ≤
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc'.agreed (entries inc'.log) := by
    rw [agreed, split, List.append_cons, TcpLayerRtoWhole.wholeRto_same
      (by rw [← List.append_cons]; exact moved) kinds]
    refine TcpLayerRtoWhole.below_of_backoff (cap := 60000) rfl ?_ whole (by rw [doubled]; push_cast; rfl)
    rw [TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_timerExpired _ _ _ _ waits]
    exact Nat.lt_succ_self _
  have sets {P : List (Entry Msg) → Entry Msg → Prop} (is_ : P (entries inc.log) (.timerExpired now.val))
      {until_ : Nat} (bound : until_ ≤ now.val + row'.rtt.rto.val) : TimerFrom inc' P until_ :=
    TimerFrom.set split is_ (le_refl now.val) (by rw [agreed]; exact quiet)
      (fun e member => kinds e ((List.dropWhile_suffix _).subset member))
      (.inr fun _ _ member => by rcases restKind_of_mem member with ⟨_, e⟩ | e | e | e <;> nomatch e) below bound
  have una {until_ : Nat} : until_ ≤ now.val + row'.rtt.rto.val → TimerFrom inc' (startsUna row' inc') until_ :=
    sets (by unfold startsUna; rw [agreed]; exact waits)
  refine ⟨fun _ _ => una ?_, fun _ deferred => una ?_⟩
  · rw [deadline]; exact Nat.min_le_left _ _
  · exact Nat.add_le_add_right (since deferred) _

/-- **`HoldStart` after a timeout**: the hold is over, and the timer is set from now. -/
theorem HoldStart.of_timeout {now : Nat} {cong : Option CongestionVars} {cut advised reported : Bool}
    (h : HoldStart row inc) (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ rtoBackoffEntries now cong cut advised reported)
    (four : Timed row' → Timed row)
    (deadline : row'.timers.retransmit.val = min (now + row'.rtt.rto.val) seq.FAR.val)
    (free : row'.ecn.timer_hold = false) : HoldStart row' inc' := by
  refine h.release agreed log (fun y m member => ?_) four free fun _ =>
    ⟨.timerExpired now, by rw [log, rtoBackoffEntries_eq]; simp, by
      rw [deadline]; exact Nat.min_le_left _ _⟩
  rw [rtoBackoffEntries_eq] at member
  rcases List.mem_cons.mp member with e | member
  · nomatch e
  · rcases restKind_of_mem member with ⟨_, e⟩ | e | e | e <;> nomatch e

end TcpLayerTopRowRecovery
