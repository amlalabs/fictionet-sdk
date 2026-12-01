import TcpLayerTopRowsInvPlus

/-! # No fast recovery with nothing outstanding

A row with our SYN sent and nothing outstanding (SND.UNA = SND.MAX) is not in fast recovery:
in fast recovery SND.UNA is at most `recover` (`RowReads.fast_una_le`), while `newreno_sync`
puts `recover + 1` at most SND.MAX (NewReno recovery open) or below SND.UNA (closed). So a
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

#print axioms FastGate.of_kept_not_fast
#print axioms not_fast_of_idle_row
#print axioms FastGate.of_idle_row

end TcpLayerTopRowRecovery
