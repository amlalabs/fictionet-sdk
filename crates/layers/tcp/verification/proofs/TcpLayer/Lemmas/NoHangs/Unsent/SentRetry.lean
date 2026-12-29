import TcpLayer.Lemmas.NoHangs.Unsent.RetryLe
import TcpLayer.Lemmas.Flight.SentTrace
import TcpLayer.Lemmas.PathRetry.RecordFin

/-! # What one `Conn::sent` does to the path repair

`sent_retry`: a run of `output.Conn.sent` (`crates/layers/tcp/src/output.rs`)
keeps SND.UNA and keeps or ends the row's path repair (`RetryLe`): a
repair segment (`sentRepairCond`) moves the cursor `retry_at` to the end of
its octets (`Flight::repaired`), a resend below SND.MAX moves it on, keeps
it or ends the repair (`Flight::retransmitted`), the FIN
(`Flight::record_fin`) and new data (`Flight::record_packet`,
`Flight::record`) keep the repair or end it. A
FIN alone sent while the repair owes it (`sentRepairsFin`) leaves the
repair as it was or ends it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv TcpLayerFlight

set_option autoImplicit false

namespace TcpLayerNoHangs

private theorem kept_compose {E : Type _} {f g h : flight.Flight E}
    (a : RetryKept f g) (b : FlightRetryFields g h) : RetryKept f h := by
  rcases a with k | z
  · exact Or.inl (k.trans b)
  · exact Or.inr (b.upper.trans z)

/-- The table `stored` after the repair or resend of old data, and what the rest of the send
does to it: it keeps or ends the repair, a FIN the repair owed ends or keeps it, and after a FIN
alone the repair owes none. -/
theorem sent_retry_stages {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c a : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM c built now = ok a) :
    ∃ stored, SentRepairRun eR eM c built.plan stored ∧ RetryLe stored a.flight ∧
      (sentRepairsFin c built.plan = true → RetryKept stored a.flight) ∧
      ∀ (law : PoolProofs.Lawful eR eM) (iss una maxBound textBound : Nat),
        FlightWf law stored iss una maxBound textBound → sentHasFin built.plan ≠ 0#u64 →
        a.flight.retry_fin = false := by
  obtain ⟨_, _, _, ⟨stored, finished, mid, _, _, _, _, repair, finw, hmid, _, _, record, _, _⟩⟩ :=
    sent_flight_trace iR iM eR eM run
  -- The record of new data keeps the repair's fields.
  have recF : FlightRetryFields finished a.flight := by
    rw [← hmid]
    generalize a.flight = af at record ⊢
    match record with
    | .kept .. => exact ⟨rfl, rfl, rfl⟩
    | .recorded (rec_ok := r) .. => exact record_kept r
  refine ⟨stored, repair, ?_⟩
  cases finw with
  | none noFin => exact ⟨.of_fields recF, fun _ => Or.inl recF, fun _ _ _ _ _ _ fin => (fin noFin).elim⟩
  | recorded _ _ r =>
    obtain ⟨le, kept⟩ := record_fin_le r
    exact ⟨le.trans (.of_fields recF), fun fin => kept_compose (kept fin) recF,
      fun _ _ _ _ _ wf _ => recF.fin.trans (TcpLayerPathRetry.flight_record_fin_table wf r).noRepair⟩

/-- Octets sent again from the repair's cursor, or before it, are not owed after the send. -/
theorem sent_retry_past {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c a : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM c built now = ok a)
    (text : 0 < built.plan.text.val)
    (below : built.plan.seq.val < c.incarnation.send.max.val)
    (cursor : built.plan.seq.val ≤ c.flight.retry_at.val) :
    a.flight.retry_end = 0#u64 ∨ built.plan.seq.val < a.flight.retry_at.val := by
  obtain ⟨stored, repair, le, _⟩ := sent_retry_stages iR iM eR eM run
  have past : stored.retry_end = 0#u64 ∨ built.plan.seq.val < stored.retry_at.val := by
    cases repair with
    | repaired _ endOk rep =>
      have endV := Library.add_val endOk
      exact (repaired_fields rep).symm.imp_right fun ⟨_, at_, _⟩ => by rw [at_]; omega
    | retransmitted _ _ _ endOk minOk r =>
      have endV := Library.add_val endOk
      rw [min64_eq, Result.ok.injEq] at minOk
      have stop := lesser_val _ _ ▸ congrArg UScalar.val minOk
      have farther := (lt_min (by omega) below).trans_eq stop
      exact (flight_retransmitted_retry_past r farther cursor).imp_right (Nat.lt_of_lt_of_le farther)
    | skip noRetx => exact (noRetx ⟨below, text⟩).elim
  rcases le with z | ⟨same, on, _⟩
  · exact Or.inl z
  · exact past.imp same.trans (Nat.lt_of_lt_of_le · on)

theorem sent_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c a : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM c built now = ok a)
    (planned : sentRepairCond c built.plan = true →
      output.Conn.plan_path_retry iR iM eR eM c = ok (some built.plan)) :
    a.incarnation.send.una = c.incarnation.send.una ∧ RetryLe c.flight a.flight ∧
    (sentRepairCond c built.plan = true →
      a.flight.retry_end = 0#u64 ∨ (a.flight.retry_end = c.flight.retry_end ∧
        built.plan.seq.val + built.plan.text.val ≤ a.flight.retry_at.val ∧
        (a.flight.retry_fin = true → c.flight.retry_fin = true))) ∧
    (built.plan.text = 0#u64 → sentRepairsFin c built.plan = true →
      RetryKept c.flight a.flight) := by
  obtain ⟨stored, repair, le, finKept, _⟩ := sent_retry_stages iR iM eR eM run
  -- The repair or resend of old data.
  have repairShape : (sentRepairCond c built.plan = true →
      stored.retry_end = 0#u64 ∨ (stored.retry_end = c.flight.retry_end ∧
        built.plan.seq.val + built.plan.text.val ≤ stored.retry_at.val ∧
        (stored.retry_fin = true → c.flight.retry_fin = true))) ∧
      RetryLe c.flight stored ∧
      (built.plan.text = 0#u64 → stored = c.flight) := by
    cases repair with
    | repaired cond endOk rep =>
      have endV := Library.add_val endOk
      have shape : stored.retry_end = 0#u64 ∨ (stored.retry_end = c.flight.retry_end ∧
          built.plan.seq.val + built.plan.text.val ≤ stored.retry_at.val ∧
          (stored.retry_fin = true → c.flight.retry_fin = true)) := by
        rcases repaired_fields rep with ⟨e, at_, fn⟩ | z
        · exact Or.inr ⟨e, by rw [at_]; omega, fn⟩
        · exact Or.inl z
      refine ⟨fun _ => shape, ?_, fun zero => ?_⟩
      · rcases shape with z | ⟨e, at_, fn⟩
        · exact Or.inl z
        · have text : 0 < built.plan.text.val := by
            simp only [sentRepairCond, Bool.and_eq_true, decide_eq_true_eq] at cond
            exact cond.1.2
          have := (plan_path_retry_retry_bounds (planned cond) text).2.1
          exact Or.inr ⟨e, by omega, fn⟩
      · exfalso
        simp only [sentRepairCond, Bool.and_eq_true, decide_eq_true_eq] at cond
        have pos := cond.1.2
        rw [zero] at pos
        exact absurd pos (by decide)
    | retransmitted _ hasText no _ _ r =>
      refine ⟨(fun hc => by rw [no] at hc; cases hc), retransmitted_le r, fun zero => ?_⟩
      exfalso
      rw [zero] at hasText
      exact absurd hasText (by decide)
    | skip noRetx =>
      refine ⟨fun hc => ?_, RetryLe.refl _, fun _ => rfl⟩
      exfalso
      simp only [sentRepairCond, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact noRetx ⟨hc.1.1, hc.1.2⟩
  obtain ⟨rshape, rle, rzero⟩ := repairShape
  refine ⟨(sent_flight_trace iR iM eR eM run).una, rle.trans le, fun hc => ?_,
    fun zero fin => rzero zero ▸ finKept fin⟩
  rcases le with z | ⟨same, on, fn⟩
  · exact Or.inl z
  · exact (rshape hc).imp same.trans fun ⟨e, at_, f⟩ => ⟨same.trans e, at_.trans on, f ∘ fn⟩

end TcpLayerNoHangs
