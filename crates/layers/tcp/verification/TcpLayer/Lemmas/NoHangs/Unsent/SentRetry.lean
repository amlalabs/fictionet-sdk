import TcpLayer.Lemmas.NoHangs.Unsent.RetryLe
import TcpLayer.Lemmas.Flight.SentTrace

/-! # What one `Conn::sent` does to the path repair

`sent_retry`: a run of `output.Conn.sent` (`crates/layers/tcp/src/output.rs`)
keeps SND.UNA and keeps or ends the row's path repair (`RetryLe`): a
repair segment (`sentRepairCond`) moves the cursor `retry_at` to the end of
its octets (`Flight::repaired`), a resend below SND.MAX
(`Flight::retransmitted`), the FIN (`Flight::record_fin`) and new data
(`Flight::record_packet`, `Flight::record`) keep the repair or end it. A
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

theorem sent_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c a : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM c built now = ok a)
    (cursor : sentRepairCond c built.plan = true → c.flight.retry_at.val ≤ built.plan.seq.val) :
    a.incarnation.send.una = c.incarnation.send.una ∧ RetryLe c.flight a.flight ∧
    (sentRepairCond c built.plan = true →
      a.flight.retry_end = 0#u64 ∨ (a.flight.retry_end = c.flight.retry_end ∧
        built.plan.seq.val + built.plan.text.val ≤ a.flight.retry_at.val ∧
        (a.flight.retry_fin = true → c.flight.retry_fin = true))) ∧
    (built.plan.text = 0#u64 → sentRepairsFin c built.plan = true →
      RetryKept c.flight a.flight) := by
  obtain ⟨una, _, _, ⟨stored, finished, mid, dataEnd, endSeq, _, _, repair, finw, hmid, _, _,
    record, _, _⟩⟩ := sent_flight_trace iR iM eR eM run
  -- The record of new data keeps the repair's fields.
  have recF : FlightRetryFields finished a.flight := by
    rw [← hmid]
    generalize a.flight = af at record ⊢
    match record with
    | .no_advance .. | .small_text .. => exact ⟨rfl, rfl, rfl⟩
    | .record_packet (rec_ok := r) .. => exact record_packet_kept r
    | .record_overlap (rec_ok := r) .. => exact record_kept r
  -- The FIN write.
  have finLe : RetryLe stored finished ∧
      (sentRepairsFin c built.plan = true → RetryKept stored finished) := by
    cases finw with
    | none _ => exact ⟨RetryLe.refl _, fun _ => Or.inl ⟨rfl, rfl, rfl⟩⟩
    | recorded _ _ r =>
      obtain ⟨le, kept⟩ := record_fin_le r
      exact ⟨le, kept⟩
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
        · exact Or.inr ⟨e, by have := cursor cond; omega, fn⟩
      · exfalso
        simp only [sentRepairCond, Bool.and_eq_true, decide_eq_true_eq] at cond
        have pos := cond.1.2
        rw [zero] at pos
        exact absurd pos (by decide)
    | retransmitted _ hasText no _ _ r =>
      refine ⟨(fun hc => by rw [no] at hc; cases hc), (retransmitted_kept r).le, fun zero => ?_⟩
      exfalso
      rw [zero] at hasText
      exact absurd hasText (by decide)
    | skip noRetx =>
      refine ⟨fun hc => ?_, RetryLe.refl _, fun _ => rfl⟩
      exfalso
      simp only [sentRepairCond, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact noRetx ⟨hc.1.1, hc.1.2⟩
  obtain ⟨rshape, rle, rzero⟩ := repairShape
  refine ⟨una, rle.trans (finLe.1.trans (RetryLe.of_fields recF)), fun hc => ?_,
    fun zero fin => ?_⟩
  · rcases rshape hc with z | ⟨e, at_, fn⟩
    · left
      rw [recF.upper]
      rcases finLe.1 with z' | ⟨e', _, _⟩
      · exact z'
      · exact e'.trans z
    · rcases finLe.1 with z' | ⟨e', a', f'⟩
      · exact Or.inl (recF.upper.trans z')
      · refine Or.inr ⟨recF.upper.trans (e'.trans e), ?_, fun t => fn (f' (recF.fin ▸ t))⟩
        rw [recF.cursor]
        omega
  · have k := finLe.2 fin
    rw [rzero zero] at k
    exact kept_compose k recF

end TcpLayerNoHangs
