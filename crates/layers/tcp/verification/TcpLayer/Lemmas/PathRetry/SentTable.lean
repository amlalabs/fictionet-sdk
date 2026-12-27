import TcpLayer.Lemmas.PathRetry.SentSteps
import TcpLayer.Lemmas.Flight.FinFields

/-! # The flight table after one `Conn::sent`

The three table writes of a sent segment (`SentFlightTrace`), joined: which
writer runs for which plan, and what the path retry reads of the result.

* Data below SND.MAX is written by `Flight::repaired` when the plan is the
  planner's path retry, else by `Flight::retransmitted`.
* A FIN is written by `Flight::record_fin`.
* Data at or past SND.MAX is written by `Flight::record_packet` (the segment
  starts at SND.MAX) or `Flight::record` (it starts below).

The segment carries no more text than the MSS (`fits`), so no position it
carried stays selectable and no position becomes selectable (`SentKeeps`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv
open TcpLayerFlight (PacketReplacementOrigin SentFlightTrace sent_repair_fin_fields
  sent_record_fin_fields)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The table of `after` against the table of `before`, one `Conn::sent` of
`plan` apart; `dataEnd` is the end of the segment's text. -/
structure SentTable (law : PoolProofs.Lawful eR eM) (before after : conn.Conn B E)
    (plan : output.Plan) (header : Usize) (dataEnd : U64) : Prop where
  keeps : SentKeeps law before.flight after.flight before.incarnation.send.una.val
    before.incarnation.agreed.send_mss.val plan.seq.val dataEnd.val
  origin : PacketReplacementOrigin law before.flight after.flight plan.seq.val dataEnd.val
  pending : PendingWf law after.flight (max before.incarnation.send.max.val dataEnd.val)
  /-- A FIN repair still pending: the segment carried no FIN. -/
  repair : after.flight.retry_fin = true →
    sentHasFin plan = 0#u64 ∧ before.flight.retry_fin = true
  finKept : sentHasFin plan = 0#u64 →
    after.flight.fin_packet_len = before.flight.fin_packet_len
  finStored : sentHasFin plan ≠ 0#u64 → after.flight.fin_packet_len ≠ 0#u64 →
    after.flight.fin_packet_len.val = plan.text.val + header.val

/-- **The table after a run of `Conn::sent`.** `retryPlan`: a segment that
`Conn::sent` treats as a path repair is the plan of `Conn::plan_path_retry`
(`plan_owed_origin` gives this for a planned segment). -/
theorem sent_table {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {built : output.Built} {textBound : Nat}
    (wf : FlightWf law before.flight before.incarnation.send.iss.val
      before.incarnation.send.una.val before.incarnation.send.max.val textBound)
    (pending : PendingWf law before.flight before.incarnation.send.max.val)
    (marked : before.flight.pending_packet_end ≠ 0#u64 → before.flight.retry_end ≠ 0#u64)
    (maxInRange : before.incarnation.send.max.val < seq.LIMIT.val)
    (room : before.incarnation.send.max.val - before.incarnation.send.una.val ≤ 1073741826)
    (textLimit : textBound < seq.LIMIT.val)
    (seqLe : built.plan.seq.val ≤ before.incarnation.send.max.val)
    (fits : built.plan.text.val ≤ before.incarnation.agreed.send_mss.val)
    (small : built.plan.text.val ≤ 65535)
    (dataBound : 0 < built.plan.text.val →
      built.plan.seq.val + built.plan.text.val ≤ textBound)
    (textPastIss : 0 < built.plan.text.val →
      before.incarnation.send.iss.val < built.plan.seq.val)
    (retryPlan : sentRepairCond before built.plan = true →
      output.Conn.plan_path_retry bR bM eR eM before = ok (some built.plan))
    (trace : SentFlightTrace eR eM before after built) :
    ∃ dataEnd endSeq : U64,
      built.plan.seq + built.plan.text = ok dataEnd ∧
      endSeq.val = dataEnd.val + (sentHasSyn built.plan).val + (sentHasFin built.plan).val ∧
      after.incarnation.send.max.val = max before.incarnation.send.max.val endSeq.val ∧
      after.incarnation.send.fin =
        (if sentHasFin built.plan = 0#u64 then before.incarnation.send.fin else .Sent dataEnd) ∧
      SentTable law before after built.plan built.header dataEnd := by
  obtain ⟨stored, finished, mid, dataEnd, endSeq, added, endValue, repair, finWrite, midFlight,
    midUna, midMax, record, maxAfter, finAfter⟩ := trace.writes
  have dataValue : dataEnd.val = built.plan.seq.val + built.plan.text.val := Library.add_val added
  have bound : 0 < built.plan.text.val → dataEnd.val ≤ textBound := by
    intro positive
    have limit := dataBound positive
    omega
  obtain ⟨keepsR, originR, pendingR, wfR⟩ := sent_repair_table wf pending marked maxInRange room
    added fits small bound textPastIss retryPlan repair
  obtain ⟨keepsF, originF, pendingF, wfF, finNone, finSome⟩ :=
    sent_fin_table (una := before.incarnation.send.una.val)
      (mss := before.incarnation.agreed.send_mss.val)
      (at_ := min dataEnd.val before.incarnation.send.max.val) wfR pendingR keepsR.marked finWrite
  subst midFlight
  obtain ⟨keepsC, originC, pendingC, _⟩ :=
    sent_record_table (mss := before.incarnation.agreed.send_mss.val) wfF pendingF keepsF.marked
      midUna room added fits small bound textPastIss seqLe textLimit maxInRange record
  have fieldsR := sent_repair_fin_fields repair
  have fieldsC := sent_record_fin_fields record
  have groupEnd : ∀ k, k < before.flight.len.val →
      (flightGroupAt law before.flight k).2.1 ≤ before.incarnation.send.max.val := by
    intro k old
    obtain ⟨_, _, _, _, stop, _⟩ := wf.groups_wf k old
    exact stop
  refine ⟨dataEnd, endSeq, added, endValue, ?_, finAfter, ?_, ?_, pendingC, ?_, ?_, ?_⟩
  · rw [maxAfter]
    unfold sentMaxSeq
    rw [midMax]
    by_cases advances : endSeq > before.incarnation.send.max
    · rw [ite_eq_left advances]
      have later : before.incarnation.send.max.val < endSeq.val := advances
      omega
    · rw [ite_eq_right advances]
      have earlier : ¬ before.incarnation.send.max.val < endSeq.val := advances
      omega
  · refine SentKeeps.join (SentKeeps.join (start := built.plan.seq.val)
      (finish := min dataEnd.val before.incarnation.send.max.val) keepsR keepsF
      (fun _ _ _ outside _ => outside)) keepsC ?_
    intro pos _ selectable outside1 outside2
    have below := selectable.below wf
    omega
  · refine origin_join (origin_join (start := built.plan.seq.val)
      (finish := min dataEnd.val before.incarnation.send.max.val) originR originF
      (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun empty => absurd empty (Nat.lt_irrefl _))
      (fun _ _ _ _ _ outside _ => outside)) originC (fun _ => by omega) (fun _ => by omega) ?_
    intro k pos old _ high outside1 outside2
    have stop := groupEnd k old
    omega
  · intro pendingRepair
    have midRepair := fieldsC.pending pendingRepair
    by_cases noFin : sentHasFin built.plan = 0#u64
    · rw [finNone noFin] at midRepair
      exact ⟨noFin, fieldsR.pending midRepair⟩
    · rw [(finSome noFin).1] at midRepair
      cases midRepair
  · intro noFin
    rw [fieldsC.length, finNone noFin]
    exact fieldsR.length
  · intro hasFin present
    obtain ⟨_, packetLen, length, storedLen⟩ := finSome hasFin
    rw [fieldsC.length] at present ⊢
    have headerVal := Library.cast_usize_u64_val built.header
    have lengthVal := Library.add_val length
    rcases storedLen with recorded | ⟨none, _⟩
    · rw [recorded]
      omega
    · exact (present none).elim

end TcpLayerPathRetry
