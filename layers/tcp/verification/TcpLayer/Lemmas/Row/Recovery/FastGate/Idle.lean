import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Scoreboard

/-! # No fast recovery with nothing outstanding

A row with our SYN sent and nothing outstanding (SND.UNA = SND.MAX) is not in fast recovery:
in fast recovery SND.UNA is at most `recover` (`RowReads.fast_una_le`), while `newreno_sync`
puts `recover + 1` at most SND.MAX (NewReno recovery open), below SND.UNA (closed), or
`recover` at SND.UNA = SND.MAX with the row not in fast recovery (a held expiry). So a
step that keeps the `FastGate` clause fields of such a row keeps `FastGate` whatever it
appends (`FastGate.of_idle_row`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

theorem not_fast_of_idle_row {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rec : RowRecovery row inc) (fastUna : TcpLayerTopRowReads.FastUnaLe row)
    (four : HasFourTuple row.state) (sent : row.send.iss.val < row.send.max.val)
    (idle : row.send.una.val = row.send.max.val) :
    row.congestion.recovery ≠ .Fast := by
  intro hf
  have hle := fastUna four hf
  obtain ⟨hsome, hnone⟩ := rec.newreno_sync four sent
  cases he : newRenoRecoveryEnd inc.agreed (entries inc.log) with
  | none => have := hnone he; omega
  | some e =>
    obtain ⟨-, -, h3⟩ := hsome e he
    rcases h3 with h3 | ⟨_, _, hnf⟩
    · omega
    · exact hnf hf

/-- **The idle frame.** -/
theorem FastGate.of_idle_row {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : FastGate row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent)
    (next : row'.send.next = row.send.next) (smax : row'.send.max = row.send.max)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (repair : row'.congestion.repair = row.congestion.repair)
    (sackA : row'.agreed.sack = row.agreed.sack)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (budget : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget)
    (sent : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent)
    (epPartial : row'.send_cold.ep_partial = row.send_cold.ep_partial)
    (notFast : row.congestion.recovery ≠ .Fast)
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h) :
    FastGate row' inc' :=
  h.of_same four state next smax recovery recover repair sackA resend credit budget sent epPartial
    (fun hfa _ _ => absurd hfa notFast) limited

/-- Outside fast recovery after the step: SND.NXT, SND.MAX, `recover`, the repair, the SACK
agreement and whether the row is in SYN-SENT kept. -/
theorem FastGate.of_kept_not_fast {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : FastGate row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent)
    (next : row'.send.next = row.send.next) (smax : row'.send.max = row.send.max)
    (recover : row'.congestion.recover = row.congestion.recover)
    (repair : row'.congestion.repair = row.congestion.repair)
    (sackA : row'.agreed.sack = row.agreed.sack)
    (limited : LimitedOk row → LimitedOk row')
    (notFast : row'.congestion.recovery ≠ .Fast) : FastGate row' inc' :=
  FastGate.of_not_fast
    (fun f hn => by
      rw [recover, smax]
      exact (h (four f)).1 (fun e => hn (by rw [next, smax]; exact e)))
    (fun f hs ho => by
      rw [repair]
      exact (h (four f)).2.1 (fun e => hs (state.mpr e)) (by rw [← sackA]; exact ho))
    (fun f => limited (h.limitedOk (four f)))
    notFast

/-- **NewReno's recovery end across a held expiry.** A retransmission timeout while the
first segment is held below TCP (SND.UNA = SND.MAX, nothing outstanding) moves the end to one
past the held segment's position, SND.UNA + 1 (`newRenoRecoveryEnd`), and native `recover` to
SND.UNA (`backoff_waiting_first`, RFC 6582 section 3.2 step 4). The row is not in fast
recovery (`not_fast_of_idle_row`), so the held clause of `newreno_sync` holds. -/
theorem newreno_sync_heldExpiry {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (fastUna : TcpLayerTopRowReads.FastUnaLe row)
    (four : HasFourTuple row.state) (sent : row.send.iss.val < row.send.max.val)
    (idle : row.send.una = row.send.max) (held : row.retrans.first_handoff = .Deferred)
    (out : earliestOutstanding inc.agreed (proj (entries inc.log)) = none)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (recover : row'.congestion.recover = row.send.una)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, Quiet e) :
    (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
      e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
      row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
      (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
        (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
          row'.congestion.recovery ≠ .Fast))) ∧
    (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
      row'.congestion.recover.val + 1 < row'.send.una.val) := by
  have hlog : entries inc'.log = (entries inc.log ++ [.timerExpired t]) ++ es := by
    rw [log]; simp
  have hpos := (h.retryDeferred four idle held).1
  unfold earliestRtoPosition at hpos
  rw [out] at hpos
  obtain ⟨o, ho, hseq⟩ : ∃ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o ∧
      o.seq = UInt32.ofNat row.send.una.val := by
    cases hd : deferredRtoOrigin inc.agreed (entries inc.log) with
    | none => rw [hd] at hpos; cases hpos
    | some o => rw [hd] at hpos; exact ⟨o, rfl, by simpa using hpos⟩
  have hend : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
      some (UInt32.ofNat (row.send.una.val + 1)) := by
    rw [agreed, hlog, append_quiet_of_snoc _ (newRenoRecoveryEnd_snoc_quiet inc.agreed) _ _ quiet,
      newRenoRecoveryEnd_snoc_timer, out]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ho, hseq, UInt32.ofNat_add]
    rfl
  have notFast := not_fast_of_idle_row h fastUna four sent (congrArg UScalar.val idle)
  rw [hend, una, smax, recover, recovery]
  refine ⟨fun e he => ?_, fun he => by cases he⟩
  cases he
  exact ⟨rfl, Nat.le_succ _, Or.inr ⟨congrArg UScalar.val idle, rfl, notFast⟩⟩

#print axioms FastGate.of_kept_not_fast
#print axioms not_fast_of_idle_row
#print axioms FastGate.of_idle_row
#print axioms newreno_sync_heldExpiry

end TcpLayerTopRowRecovery
