import TcpLayer.Lemmas.Flight.AlikeResent
import TcpLayer.Lemmas.Flight.SentTrace

/-! # A segment sent leaves alike tables alike

`Conn::sent` writes the table at most three times: for text that goes again, for the FIN, and for new text. It
puts at most five groups more in it, and none without text. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {size size' more : Nat}

private theorem Alike.fin_write {one two one' two' : flight.Flight E} (alike : Alike lw size size' (more + 1) one two)
    {plan : output.Plan} {header : Usize} {repairs again : Bool}
    (run : SentFinWrite eR eM plan header repairs again one one')
    (run' : SentFinWrite eR eM plan header repairs again two two') : Alike lw size size' (more + 1) one' two' := by
  cases run with
  | none noFin =>
    cases run' with
    | none => exact alike
    | recorded fin => exact absurd noFin fin
  | recorded fin length run =>
    cases run' with
    | none noFin => exact absurd noFin fin
    | recorded _ length' run' =>
      cases Library.ok_inj (length.symm.trans length')
      cases (flight_record_fin_effect ..).mp run with
      | mk capacity =>
      cases (flight_record_fin_effect ..).mp run' with
      | mk capacity' =>
      obtain ⟨alike, counted, counted'⟩ := alike.ensured capacity capacity'
      simp only [flightRecordedFin, bne_iff_ne, ne_eq, ← alike.no_place counted counted']
      split
      · split <;> exact alike.marked rfl (by rw [alike.marks])
      · exact alike

variable {B : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}

/-- **After a segment the table is the one that a table with other places holds**, where each had room for the five
groups a segment adds at most, or both have as many places. -/
theorem Alike.sent {row after after' : conn.Conn B E} {other : flight.Flight E} {built : output.Built} {now : U64}
    (alike : Alike lw size size' (more + 5) row.flight other) {iss una maxBound textBound : Nat}
    (wf : FlightWf lw row.flight iss una maxBound textBound)
    (run : output.Conn.sent iR iM eR eM row built now = ok after)
    (run' : output.Conn.sent iR iM eR eM { row with flight := other } built now = ok after') :
    Alike lw size size' (if built.plan.text = 0#u64 then more + 5 else more) after.flight after'.flight := by
  obtain ⟨_, _, _, stored, finished, mid, data_end, end_seq, data_ok, end_val, repair, fin, rfl, una_eq, max_eq, record, _⟩ :=
    sent_flight_trace iR iM eR eM run
  obtain ⟨_, _, _, stored', finished', mid', data_end', end_seq', data_ok', end_val', repair', fin', rfl, una_eq', max_eq', record', _⟩ :=
    sent_flight_trace iR iM eR eM run'
  cases Library.ok_inj (data_ok.symm.trans data_ok')
  obtain rfl : end_seq' = end_seq := UScalar.eq_of_val_eq (end_val'.trans end_val.symm)
  have retry_end : other.retry_end = row.flight.retry_end := by rw [alike.marks]
  have retry_fin : other.retry_fin = row.flight.retry_fin := by rw [alike.marks]
  have cond : sentRepairCond { row with flight := other } built.plan = sentRepairCond row built.plan := by
    simp only [sentRepairCond, sentRepairReady, retry_end]
  have fins : sentRepairsFin { row with flight := other } built.plan = sentRepairsFin row built.plan := by
    simp only [sentRepairsFin, sentRepairReady, retry_end, retry_fin]
  have repairs (cond_ : sentRepairCond row built.plan = true) :
      built.plan.seq < row.incarnation.send.max ∧ built.plan.text > 0#u64 := by
    simp only [sentRepairCond, Bool.and_eq_true, decide_eq_true_eq] at cond_
    exact cond_.1
  rw [fins] at fin'
  have una_same : mid'.incarnation.send.una = mid.incarnation.send.una := una_eq'.trans una_eq.symm
  have max_same : mid'.incarnation.send.max = mid.incarnation.send.max := max_eq'.trans max_eq.symm
  generalize after.flight = done at record ⊢
  generalize after'.flight = done' at record' ⊢
  have recorded {level : Nat} (alike : Alike lw size size' (level + 1) mid.flight mid'.flight) :
      Alike lw size size' level done done' := by
    cases record with
    | kept none_ =>
      cases record' with
      | kept => exact alike.weaken (by omega)
      | recorded advances fresh => exact absurd ⟨max_same ▸ advances, fresh⟩ none_
    | recorded advances fresh run =>
      cases record' with
      | kept none_ => exact absurd ⟨max_same.symm ▸ advances, fresh⟩ none_
      | recorded _ _ run' => exact alike.record run (una_same ▸ run')
  split
  · next none_ =>
    have no_text {row : conn.Conn B E} : ¬ (built.plan.seq < row.incarnation.send.max ∧ built.plan.text > 0#u64) := by
      rw [none_]; exact fun both => absurd both.2 (Nat.lt_irrefl _)
    have old {row : conn.Conn B E} : ¬ data_end > greater built.plan.seq row.incarnation.send.max := by
      have := Library.add_val data_ok
      have := greater_val built.plan.seq row.incarnation.send.max
      rw [none_] at *
      scalar_tac
    cases repair with
    | repaired cond_ => exact absurd (repairs cond_) no_text
    | retransmitted before_max has_text => exact absurd ⟨before_max, has_text⟩ no_text
    | skip =>
    cases repair' with
    | repaired cond_ => exact absurd (repairs (cond.symm.trans cond_)) no_text
    | retransmitted before_max has_text => exact absurd ⟨before_max, has_text⟩ no_text
    | skip =>
    cases record with
    | recorded _ fresh => exact absurd fresh old
    | kept =>
    cases record' with
    | recorded _ fresh => exact absurd fresh old
    | kept => exact Alike.fin_write alike fin fin'
  · refine recorded (Alike.fin_write ?_ fin fin')
    cases repair with
    | repaired cond_ end_ok repaired_ok =>
      cases repair' with
      | repaired _ end_ok' repaired_ok' =>
        cases Library.ok_inj (end_ok.symm.trans end_ok')
        exact Alike.repaired alike repaired_ok repaired_ok'
      | retransmitted _ _ no_repair => rw [cond, cond_] at no_repair; cases no_repair
      | skip no_retx => exact absurd (repairs cond_) no_retx
    | retransmitted before_max has_text no_repair end_ok min_ok retrans_ok =>
      cases repair' with
      | repaired cond_ => rw [cond, no_repair] at cond_; cases cond_
      | retransmitted _ _ _ end_ok' min_ok' retrans_ok' =>
        cases Library.ok_inj (end_ok.symm.trans end_ok')
        cases Library.ok_inj (min_ok.symm.trans min_ok')
        exact Alike.retransmitted alike wf retrans_ok retrans_ok'
      | skip no_retx => exact absurd ⟨before_max, has_text⟩ no_retx
    | skip no_retx =>
      cases repair' with
      | repaired cond_ => exact absurd (repairs (cond.symm.trans cond_)) no_retx
      | retransmitted before_max has_text => exact absurd ⟨before_max, has_text⟩ no_retx
      | skip => exact alike.weaken (by omega)

end TcpLayerFlight
