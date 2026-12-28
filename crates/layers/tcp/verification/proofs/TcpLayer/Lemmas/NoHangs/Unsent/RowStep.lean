import TcpLayer.Lemmas.NoHangs.Unsent.Parts
import TcpLayer.Lemmas.NoHangs.Unsent.SentSilent
import TcpLayer.Lemmas.NoHangs.Unsent.SentRetry
import TcpLayer.Lemmas.NoHangs.Unsent.LostPlan
import TcpLayer.Lemmas.PathRetry.Emit

/-! # A refused segment lowers its row's `rowSilent`

`row_unsent_lt`: the row `prepare` chose, its segment recorded as sent
(`Conn::sent`) and lost (`refused_after_sent`, `unsentAfterSent`), has a
lower `rowSilent` at the time the moves run. Every part keeps or falls:
SND.NXT moves on, the resend cursor and the path repair move on or end,
the ACK, the ask, the SYN and the FIN still to go only clear, and the timers and
probe bits do not rise together (a probe answer cleared by the segment may
let the user timeout fall due, and pays for it). One part falls, by the
segment's kind (`PlanFacts.progress`): SND.NXT past where it was (the
cursor, below SND.UNA + `rowFlight` once the segment is recorded), the first
resend or a lost one, a keep-alive or a closed window's probe, an ACK, or the path repair. A due
retransmission timeout would hold the cursor and its move back together;
on the row `prepare` ticked or found waiting it is not due (`quiet`), and a
row marked deferred at this time counts neither. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstSent TcpLayerTopTimersBurstHost
open TcpEffect (sentRepairCond sentRepairsFin sentRepairReady sentHasFin sentSynFin)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {B E : Type}

/-- `tickingAt` of a row whose timers and state keep or fall, and whose idle
timer is due at most `k` more, or whose SYN,ACK goes again. -/
theorem tickingAt_le_of {e : Nat} {cold : Bool} {c a : conn.Conn B E} (k : Nat)
    (tw : a.incarnation.timers.time_wait = c.incarnation.timers.time_wait)
    (far : a.incarnation.tw_at_far = c.incarnation.tw_at_far)
    (st : a.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ a.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ a.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ a.incarnation.state = .LastAck))
    (sent : c.incarnation.send.una.val < c.incarnation.send.next.val →
      a.incarnation.send.una.val < a.incarnation.send.next.val)
    (idle : reachedAt a.incarnation.timers.idle e ≤ reachedAt c.incarnation.timers.idle e + k ∨
      cold = false ∧ ResentHalfOpen c a)
    (rto : reachedAt a.incarnation.timers.retransmit e ≤ reachedAt c.incarnation.timers.retransmit e)
    (ack : reachedAt a.incarnation.timers.ack e ≤ reachedAt c.incarnation.timers.ack e) :
    tickingAt e cold a ≤ tickingAt e cold c + k := by
  unfold tickingAt
  cases cold
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := reachedAt_le a.incarnation.timers.idle e
    have h2 := reachedAt_le c.incarnation.timers.idle e
    have live := liveCount_sent (k := k) (b := 1 - reachedAt c.incarnation.timers.idle e)
      (b' := 1 - reachedAt a.incarnation.timers.idle e) st sent rto
      (idle.imp (fun h => ⟨h, by omega⟩) And.right) (by omega)
    have farBit : (match a.incarnation.state with
        | .TimeWait => if c.incarnation.timers.time_wait = seq.FAR ∧ c.incarnation.tw_at_far = true ∧
            e = seq.FAR.val then 1 else 0
        | _ => 0) ≤
        (match c.incarnation.state with
        | .TimeWait => if c.incarnation.timers.time_wait = seq.FAR ∧ c.incarnation.tw_at_far = true ∧
            e = seq.FAR.val then 1 else 0
        | _ => 0) := by
      rcases st with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]
      all_goals rw [h]; exact Nat.zero_le _
    rw [tw, far]
    have sum : ∀ {w f f' i i' t t' a a' l l' : Nat}, f' ≤ f → t' ≤ t → a' ≤ a → i' + l' ≤ i + l + k →
        w + f' + i' + t' + a' + l' ≤ w + f + i + t + a + l + k := by omega
    exact sum farBit rto ack live
  · simpa only [↓reduceIte] using idle.resolve_right fun h => Bool.noConfusion h.1

theorem reachedAt_eq_timerReached (t clk : U64) : reachedAt t clk.val = timerReached t clk := rfl

/-- The refusal keeps every part but SND.NXT, which it moves to SND.MAX or keeps. -/
theorem unsentAfterSent_next {occ : Bool} {a : conn.Conn B E}
    (bound : a.incarnation.send.next.val ≤ a.incarnation.send.max.val) :
    a.incarnation.send.next.val ≤ (unsentAfterSent occ a).incarnation.send.next.val ∧
      (unsentAfterSent occ a).incarnation.send.next.val ≤ a.incarnation.send.max.val := by
  unfold unsentAfterSent
  dsimp only
  split
  · exact ⟨bound, le_refl _⟩
  · exact ⟨le_refl _, bound⟩

theorem cursorP_le_of {c a : conn.Conn B E}
    (una : a.incarnation.send.una = c.incarnation.send.una)
    (next : c.incarnation.send.next.val ≤ a.incarnation.send.next.val)
    (fl : rowFlight a ≤ rowFlight c) : cursorP a ≤ cursorP c := by
  unfold cursorP; rw [una]; omega

theorem cursorP_lt_of {c a : conn.Conn B E}
    (una : a.incarnation.send.una = c.incarnation.send.una)
    (unaNext : c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (next : c.incarnation.send.next.val < a.incarnation.send.next.val)
    (room : a.incarnation.send.next.val ≤ c.incarnation.send.una.val + rowFlight a)
    (fl : rowFlight a ≤ rowFlight c) :
    cursorP a < cursorP c := by
  unfold cursorP; rw [una]; omega

theorem finUnsentBit_le_of_next {c a : conn.Conn B E}
    (fin : a.incarnation.send.fin = c.incarnation.send.fin)
    (next : c.incarnation.send.next.val ≤ a.incarnation.send.next.val) :
    finUnsentBit a ≤ finUnsentBit c := by
  unfold finUnsentBit
  rw [fin]
  split
  · exact le_refl _
  · exact le_refl _
  · rename_i at' _
    by_cases h : a.incarnation.send.next.val ≤ at'.val
    · rw [ite_pos' h, ite_pos' (le_trans next h)]
    · rw [ite_neg' h]; exact Nat.zero_le _

theorem finUnsentBit_sent {a : conn.Conn B E} {at' : U64}
    (fin : a.incarnation.send.fin = .Sent at')
    (past : at'.val < a.incarnation.send.next.val) : finUnsentBit a = 0 := by
  unfold finUnsentBit
  rw [fin]
  dsimp only
  rw [ite_neg' (by omega)]

end TcpLayerNoHangs
