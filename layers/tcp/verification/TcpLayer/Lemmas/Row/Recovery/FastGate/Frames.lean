import TcpLayer.Lemmas.Row.Recovery.FastGate
/-! # Frames of `FastGate` for steps outside fast recovery

* `FastGate.of_timeout`: a step that leaves the row outside fast recovery with `recover` one
  below SND.MAX (a retransmission timeout) and keeps the repair, the SACK agreement and
  whether the row is in SYN-SENT.
* `FastGate.of_clean`: a step that keeps the clause fields on a row that is not in fast
  recovery while the connection is established (nothing outstanding: no loss episode and no
  NewReno recovery, `cong_sync`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- Lowering a deferred first handoff keeps the loss episode. -/
theorem lossEpisode_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Msg)) (t : Nat) (y : UInt32)
    (syn : Bool) : lossEpisode a (tr ++ [.lowerDeferred t y syn]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- The `COLD_LIMITED` clause of `FastGate`: Limited Transmit credit only with the bit set. -/
abbrev LimitedOk {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.send_cold.limited_credit ≠ 0#u8 → (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0

theorem LimitedOk.of_zero {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : row.send_cold.limited_credit = 0#u8) : LimitedOk row := fun c => absurd h c

theorem LimitedOk.of_kept {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : LimitedOk row)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (mask : row'.cold_mask = row.cold_mask) : LimitedOk row' := fun c => by
  rw [mask]; exact h (by rw [← credit]; exact c)

theorem LimitedOk.of_bit {Bf Rn : Type} {row row' : conn.Conn Bf Rn} (h : LimitedOk row)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (bit : (row'.cold_mask.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val)) :
    LimitedOk row' := fun c => by
  rw [bit]; exact h (by rw [← credit]; exact c)

/-- The clause of a row with its four-tuple from `FastGate`. -/
theorem FastGate.limitedOk {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : FastGate row inc) (four : HasFourTuple row.state) : LimitedOk row :=
  (h four).2.2.1

/-- **The timeout frame.** -/
theorem FastGate.of_timeout {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : FastGate row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent)
    (sackA : row'.agreed.sack = row.agreed.sack)
    (repair : row'.congestion.repair = row.congestion.repair)
    (recover : row'.congestion.recover.val + 1 = row'.send.max.val)
    (limited : LimitedOk row → LimitedOk row')
    (notFast : row'.congestion.recovery ≠ .Fast) : FastGate row' inc' :=
  FastGate.of_not_fast (fun _ _ => recover)
    (fun f hs ho => by
      rw [repair]
      exact (h (four f)).2.1 (fun e => hs (state.mpr e)) (by rw [← sackA]; exact ho))
    (fun f => limited (h.limitedOk (four f)))
    notFast

/-- `cong_sync`: a row in fast recovery while established is in NewReno recovery or a loss
episode. -/
theorem not_fast_of_clean {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (clean : established inc.agreed inc.proto = true →
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none) :
    row.congestion.recovery = .Fast → established inc.agreed inc.proto = true → False := by
  intro hf he
  obtain ⟨-, -, -, -, -, hfi, -⟩ := hrm.cong_sync four he
  obtain ⟨hr, hl⟩ := clean he
  rcases hfi.mp hf with h1 | h1
  · rw [hr] at h1; cases h1
  · rw [hl] at h1; cases h1

/-- **The clean frame.** Every clause field kept, and the row is not in fast recovery while
established: the clauses outside the partial-ACK one are kept, and that one is vacuous. -/
theorem FastGate.of_clean {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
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
    (est : established inc'.agreed inc'.proto = true → established inc.agreed inc.proto = true)
    (noFast : row.congestion.recovery = .Fast → established inc.agreed inc.proto = true → False)
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h) :
    FastGate row' inc' :=
  h.of_same four state next smax recovery recover repair sackA resend credit budget sent epPartial
    (fun hfa _ he => (noFast hfa (est he)).elim) limited

/-- The frame where the resend is kept or cleared. -/
theorem FastGate.of_same_or_no {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : FastGate row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = .SynSent ↔ row.state = .SynSent)
    (next : row'.send.next = row.send.next) (smax : row'.send.max = row.send.max)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (repair : row'.congestion.repair = row.congestion.repair)
    (sackA : row'.agreed.sack = row.agreed.sack)
    (resend : row'.incarnation.resend = row.incarnation.resend ∨ row'.incarnation.resend = .No)
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (budget : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget)
    (sent : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent)
    (epPartial : row'.send_cold.ep_partial = row.send_cold.ep_partial)
    (seen : row.congestion.recovery = .Fast → row.send_cold.ep_partial = .Seen →
      established inc'.agreed inc'.proto = true →
      established inc.agreed inc.proto = true ∧
      (SeenAck inc.agreed (entries inc.log) → SeenAck inc'.agreed (entries inc'.log)))
    (limited : (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 →
      (row'.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0 := by intro h; exact h) :
    FastGate row' inc' := by
  intro hf
  obtain ⟨n, s, lm, fa⟩ := h (four hf)
  refine ⟨fun hn => ?_, fun hs ho => ?_, fun hc => limited (lm (by rw [← credit]; exact hc)),
    fun hfa => ?_⟩
  · rw [next, smax] at hn; rw [recover, smax]; exact n hn
  · rw [repair]; exact s (fun e => hs (state.mpr e)) (by rw [← sackA]; exact ho)
  · rw [recovery] at hfa
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fa hfa
    refine ⟨by rw [next, smax]; exact f1, by rw [credit]; exact f2, by rw [budget]; exact f3,
      fun hl => ?_, fun hl => ?_, fun hp he => ?_⟩
    · rcases resend with r | r
      · rw [sent, budget]; exact f4 (by rw [← r]; exact hl)
      · rw [r] at hl; cases hl
    · rcases resend with r | r
      · rw [sent, budget, repair, epPartial]; exact f5 (by rw [← r]; exact hl)
      · rw [r] at hl; cases hl
    · rw [epPartial] at hp
      obtain ⟨he0, hs⟩ := seen hfa hp he
      exact hs (f6 hp he0)

#print axioms lossEpisode_snoc_lowerDeferred
#print axioms FastGate.of_same_or_no
#print axioms FastGate.of_timeout
#print axioms not_fast_of_clean
#print axioms FastGate.of_clean

end TcpLayerTopRowRecovery
